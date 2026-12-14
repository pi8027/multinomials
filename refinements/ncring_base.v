(* Original work copyright INRIA, CNRS and Coq/Rocq contributors              *)
(* Modified work copyright 2026 Inria                                         *)
(*                                                                            *)
(* This file was derived from Ncring_polynom.v of the Rocq standard library.  *)
(* The original copyright notice is included below.                           *)

(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

From HB Require Import structures.
From Stdlib Require Import BinPos BinNat BinInt.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import bigop nmodule rings_modules_and_algebras.
From mathcomp Require Import BinInt_ext syntax.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.

Local Open Scope ring_scope.

Import GRing.Theory.

(******************************************************************************)
(* Computation-oriented representation of (non-commutative) polynomials       *)
(******************************************************************************)
Module NCPol.

Section Def.
Context (C : Type) (eqbC : C -> C -> bool).

Inductive t : Type :=
  | Pc : C -> t
  (* [PX i n P Q] represents [X_i^n * P + Q] *)
  | PX : positive -> positive -> t -> t -> t.

(* On normal forms:                                                           *)
(* - [PX i n (PX i m P zeroP) Q] can be normalised to [PX i (n + m) P Q].     *)
(* - For any [PX i n P1 (PX j m P2 P3)], [i] must be smaller than [j].        *)

Fixpoint eqbP (P P' : t) : bool :=
  match P, P' with
  | Pc c, Pc c' => eqbC c c'
  | PX i n P Q, PX i' n' P' Q' =>
      [&& Pos.eqb i i', Pos.eqb n n', eqbP P P' & eqbP Q Q']
  | _, _ => false
  end.

Lemma eqbPcorrect : (forall c c' : C, eqbC c c' -> c = c') ->
  forall P P' : t, eqbP P P' -> P = P'.
Proof.
move=> HeqbC; elim=> [c|i n P IHP Q IHQ] [c'|i' n' P' Q']//=.
  by move=> /HeqbC->.
by move=> /and4P[/Pos.eqb_spec-> /Pos.eqb_spec-> /IHP-> /IHQ->].
Qed.

End Def.

Section OpsDef.
Context (C : Type) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (oppC : C -> C) (addC mulC : C -> C -> C).

Notation t := (t C).
Notation eqbP := (eqbP eqbC).

Implicit Types (P Q : t).

(* Polynomial operations *)

Definition zeroP := Pc zeroC.
Definition oneP := Pc oneC.

Definition mkXi i : t := PX i 1 oneP zeroP.

Definition mkPX i n P Q :=
  match P with
  | Pc c => if eqbC c zeroC then Q else PX i n P Q
  | PX i' n' Pl Pr =>
    if Pos.eqb i i' && eqbP Pr zeroP then
      PX i (Pos.add n n') Pl Q
    else
      PX i n P Q
  end.

(* Opposite *)
Fixpoint oppP P : t :=
  match P with
  | Pc c => Pc (oppC c)
  | PX i n P Q => PX i n (oppP P) (oppP Q)
  end.

Fixpoint addCP (c : C) P : t :=
  match P with
  | Pc c' => Pc (addC c c')
  | PX i n P Q => PX i n P (addCP c Q)
  end.

(* Addition *)
Section addP.
Context (addP : t -> t -> t) (P : t).

(* PX i n P zeroP + Q *)
Fixpoint addPX i n Q : t :=
  match Q with
  | Pc c => mkPX i n P Q
  | PX j m Ql Qr =>
    match Pos.compare i j with
    | Lt => mkPX i n P Q
    | Gt => mkPX j m Ql (addPX i n Qr)
    | Eq =>
      match Z.pos_sub m n with
      | Zpos k => mkPX i n (addP P (mkPX i k Ql zeroP)) Qr
      | Z0 => mkPX i n (addP P Ql) Qr
      | Zneg k => mkPX j m (addPX i k Ql) Qr
      end
    end
  end.

End addP.

Fixpoint addP P Q {struct P} : t :=
  match P with
  | Pc c => addCP c Q
  | PX i n Pl Pr =>
    let fix addP' Q {struct Q} :=
      match Q with
      | Pc c => addCP c P
      | PX j m Ql Qr =>
        match Pos.compare i j with
        | Lt => PX i n Pl (addP Pr Q)
        | Gt => PX j m Ql (addP' Qr)
        | Eq =>
          match Z.pos_sub m n with
          | Zpos k => mkPX i n (addP Pl (mkPX j k Ql zeroP)) (addP Pr Qr)
          | Zneg k => mkPX j m (addPX addP Pl i k Ql) (addP Pr Qr)
          | Z0 => mkPX i n (addP Pl Ql) (addP Pr Qr)
          end
        end
      end in
    addP' Q
  end.

(* Multiplication *)
Fixpoint mulCP_aux c P : t :=
  match P with
  | Pc c' => Pc (mulC c c')
  | PX i n Pl Pr => mkPX i n (mulCP_aux c Pl) (mulCP_aux c Pr)
  end.

Definition mulCP c P : t :=
  if eqbC c zeroC then Pc zeroC else
    if eqbC c oneC then P else
      mulCP_aux c P.

Fixpoint mulP P Q {struct P} : t :=
  match P with
  | Pc c => mulCP c Q
  | PX i n Pl Pr => addPX addP (mulP Pl Q) i n (mulP Pr Q)
  end.

Fixpoint powPpos (res P : t) (p : positive) : t :=
  match p with
  | xH => mulP res P
  | xO p => powPpos (powPpos res P p) P p
  | xI p => mulP (powPpos (powPpos res P p) P p) P
  end.

Definition powPN P n := if n is Npos p then powPpos oneP P p else oneP.

End OpsDef.

(*************************)
(* Evaluation of NCPol.t *)
(*************************)
Section EvalSemiRing.
Context (C : Type) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (addC mulC : C -> C -> C).
Context (R : pzSemiRingType) (CtoR : C -> R) (vm : positive -> R).
Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).
Context (comm_vm_CtoR : forall i c, GRing.comm (vm i) (CtoR c)).

Notation t := (t C).
Notation zeroP := (@zeroP C zeroC).
Notation oneP := (@oneP C oneC).
Notation mkPX := (@mkPX C eqbC zeroC).
Notation mkXi := (@mkXi C zeroC oneC).
Notation addCP := (@addCP C addC).
Notation addPX := (@addPX C eqbC zeroC).
Notation addP := (@addP C eqbC zeroC addC).
Notation mulCP_aux := (@mulCP_aux C eqbC zeroC mulC).
Notation mulCP := (@mulCP C eqbC zeroC oneC mulC).
Notation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Notation powPpos := (@powPpos C eqbC zeroC oneC addC mulC).
Notation powPN := (@powPN C eqbC zeroC oneC addC mulC).

Implicit Types (P Q : t).

Fixpoint evalP P : R :=
  match P with
  | Pc c => CtoR c
  | PX i n P Q => vm i ^+ Pos.to_nat n * evalP P + evalP Q
  end.

Lemma congr_eval P Q : eqbP eqbC P Q -> evalP P = evalP Q.
Proof.
elim: P Q => [c|i n P IHP Q IHQ] [c'|j m P' Q']//=; first exact: eqbCsound.
by move=> /and4P[/Pos.eqb_spec<- /Pos.eqb_spec<- /IHP<- /IHQ<-].
Qed.

Lemma eval_Pc c : evalP (Pc c) = CtoR c.
Proof. by []. Qed.

Lemma eval0P : evalP zeroP = 0.
Proof. by rewrite /= CtoR_0. Qed.

Lemma eval1P : evalP oneP = 1.
Proof. by rewrite /= CtoR_1. Qed.

Lemma eval_mkPX i n P Q :
  evalP (mkPX i n P Q) = vm i ^+ Pos.to_nat n * evalP P + evalP Q.
Proof.
case: P => [c|i' n' P [c'|i'' n'' P' P'']]/=; last by rewrite andbF.
  by have [/eqbCsound->|_]//= := ifP; rewrite CtoR_0 mulr0 add0r.
have [[/Pos.eqb_spec<- /eqbCsound->]|]//= := andP.
by rewrite CtoR_0 addr0 Pos2Nat.inj_add exprD mulrA.
Qed.

Lemma eval_mkXi i : evalP (mkXi i) = vm i.
Proof. by rewrite /= CtoR_1 CtoR_0 expr1 mulr1 addr0. Qed.

(* Addition *)
Lemma evalDPC c P : evalP (addCP c P) = CtoR c + evalP P.
Proof. by elim: P => [c'|i n Pl _ Pr IHPr]//=; rewrite IHPr addrCA. Qed.

Lemma evalDPX i n P Q :
  (forall Q, evalP (addP P Q) = evalP P + evalP Q) ->
  evalP (addPX addP P i n Q) = vm i ^+ Pos.to_nat n * evalP P + evalP Q.
Proof.
move=> IHP; elim: Q n => [c|j m Ql IHQl Qr IHQr] n/=.
  by rewrite eval_mkPX.
have [_|_|<-] := Pos_compareP.
- by rewrite eval_mkPX/= IHQr addrCA.
- by rewrite eval_mkPX/=.
have [->|k->|k->] := Z_pos_subP.
- by rewrite eval_mkPX IHP mulrDr addrA.
- rewrite eval_mkPX IHP eval_mkPX/= CtoR_0 addr0 mulrDr.
  by rewrite Pos2Nat.inj_add exprD mulrA addrA.
- by rewrite eval_mkPX IHQl mulrDr Pos2Nat.inj_add exprD mulrA addrA.
Qed.

Lemma evalDP P Q : evalP (addP P Q) = evalP P + evalP Q.
Proof.
elim: P Q => [c|i n Pl IHPl Pr IHPr] Q /=; first by rewrite evalDPC.
elim: Q => [c|j m Ql IHQl Qr IHQr]/=; first by rewrite evalDPC addrA addrAC.
have [_|_|<-] := Pos_compareP.
- by rewrite /= IHQr addrCA.
- by rewrite /= IHPr addrA.
have [->|k->|k->] := Z_pos_subP.
- by rewrite eval_mkPX IHPl IHPr mulrDr addrACA.
- rewrite eval_mkPX IHPl eval_mkPX IHPr/= CtoR_0 addr0 mulrDr addrACA.
  by rewrite Pos2Nat.inj_add exprD mulrA.
by rewrite eval_mkPX evalDPX// IHPr mulrDr addrACA Pos2Nat.inj_add exprD mulrA.
Qed.

(* Multiplication *)
Lemma evalMCP_aux c P : evalP (mulCP_aux c P) = CtoR c * evalP P.
Proof.
elim: P => [c'|i n P IHP Q IHQ]/=; first by rewrite CtoR_M.
by rewrite eval_mkPX IHP IHQ mulrDr !mulrA commrX; first exact/commr_sym.
Qed.

Lemma evalMCP c P : evalP (mulCP c P) = CtoR c * evalP P.
Proof.
rewrite /mulCP; have [/eqbCsound->|_] := ifP; first by rewrite /=CtoR_0 mul0r.
by have [/eqbCsound->|_] := ifP; [rewrite CtoR_1 mul1r | rewrite evalMCP_aux].
Qed.

Lemma evalMP P Q : evalP (mulP P Q) = evalP P * evalP Q.
Proof.
elim: P => [c|i n Pl IHPl Pr IHPr]/=; first by rewrite evalMCP.
rewrite evalDPX; first exact: evalDP.
by rewrite IHPl IHPr mulrDl mulrA.
Qed.

Lemma evalXPp res P p :
  evalP (powPpos res P p) = evalP res * evalP P ^+ Pos.to_nat p.
Proof.
elim: p res => [p IHp|p IHp|] res /=; last by rewrite evalMP.
  by rewrite evalMP 2!IHp Pos2Nat.inj_xI exprSr 2!exprD mulr1 !mulrA.
by rewrite 2!IHp Pos2Nat.inj_xO 2!exprD mulr1 !mulrA.
Qed.

Lemma evalXPN P n : evalP (powPN P n) = evalP P ^+ N.to_nat n.
Proof.
case: n => [|p]/=; first by rewrite CtoR_1.
by rewrite evalXPp/= CtoR_1 mul1r.
Qed.

(* Normalisation *)
Definition norm_semiring :=
  evalPE zeroP oneP addP mulP (fun=> zeroP) powPN (@Pc C) (fun=> zeroP) mkXi.

Let evalPE := @evalPE C R 0 1 +%R *%R (fun=> 0) (fun x n => x ^+ N.to_nat n)
                CtoR (fun=> 0) vm.

Lemma eval_norm_semiring pe : evalP (norm_semiring pe) = evalPE pe.
Proof.
elim: pe => //.
- by move=> ?; rewrite eval_mkXi.
- by move=> /= ? <- ? <-; rewrite evalDP.
- by move=> /= ? <- ? <-; rewrite evalMP.
by move=> /= ? <- ?; rewrite evalXPN.
Qed. 

End EvalSemiRing.

Section EvalRing.
Context (C : Type) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (oppC : C -> C) (addC mulC : C -> C -> C).
Context (R : pzRingType) (CtoR : C -> R) (vm : positive -> R).
Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_N : {morph CtoR : x / oppC x >-> - x}).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).
Context (comm_vm_CtoR : forall i c, GRing.comm (vm i) (CtoR c)).

Notation t := (t C).
Notation zeroP := (@zeroP C zeroC).
Notation oneP := (@oneP C oneC).
Notation mkXi := (@mkXi C zeroC oneC).
Notation oppP := (@oppP C oppC).
Notation addP := (@addP C eqbC zeroC addC).
Notation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Notation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Notation evalP := (@evalP C R CtoR vm).

Lemma evalNP P : evalP (oppP P) = - evalP P.
Proof.
elim: P => [c|i n Pl IHPl Pr IHPr]/=; first by rewrite CtoR_N.
by rewrite IHPl IHPr mulrN opprD.
Qed.

(* Normalisation *)
Definition norm_ring :=
  evalPE zeroP oneP addP mulP oppP powPN (@Pc C) (fun=> zeroP) mkXi.

Let evalPE := @evalPE C R 0 1 +%R *%R -%R (fun x n => x ^+ N.to_nat n)
                CtoR (fun=> 0) vm.

Lemma eval_norm_ring pe : evalP (norm_ring pe) = evalPE pe.
Proof.
elim: pe => //.
- by move=> ?; rewrite eval_mkXi.
- by move=> /= ? <- ? <-; rewrite evalDP.
- by move=> /= ? <- ? <-; rewrite evalMP.
- by move=> /= ? <-; rewrite evalNP.
by move=> /= ? <- ?; rewrite evalXPN.
Qed. 

End EvalRing.

End NCPol.

Arguments NCPol.evalP : simpl never.
