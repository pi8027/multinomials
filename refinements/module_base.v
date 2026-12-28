From HB Require Import structures.
From Stdlib Require Import BinPos BinNat BinInt.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import bigop nmodule rings_modules_and_algebras.
From mathcomp Require Import BinInt_ext cring_base ncring_base ring_base.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.

Local Open Scope ring_scope.

Import GRing.Theory.

(******************************************************************************)
(* Computation-oriented representation of free (semi)modules                  *)
(******************************************************************************)
Module Mod.

Section Def.

Context (C : Type) (eqbC : C -> C -> bool).

Inductive t : Type :=
  | MO : t
  | MX : positive -> C -> t -> t.

Fixpoint eqbM (v w : t) : bool :=
  match v, w with
  | MO, MO => true
  | MX i x v, MX j y w => [&& Pos.eqb i j, eqbC x y & eqbM v w]
  | _, _ => false
  end.

Lemma eqbMcorrect : (forall c c' : C, eqbC c c' -> c = c') ->
  forall v w : t, eqbM v w -> v = w.
Proof.
move=> HeqbC.
by elim=> [|i x v IHv] [|j y w]//= /and3P[/Pos.eqb_eq-> /HeqbC-> /IHv->].
Qed.

End Def.

Arguments MO {C}.

Section OpsDef.
Context (C : Type) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (oppC : C -> C) (addC mulC : C -> C -> C).

Abbreviation t := (t C).

Implicit Types (v w : t).

Definition mkMinj i v : t :=
  if v is MX i' x v then MX (Pos.add i i') x v else MO.

Definition mkMX i x v : t := if eqbC x zeroC then mkMinj i v else MX i x v.

Definition mkXi i : t := MX i oneC MO.

(* Opposite *)
Fixpoint oppM v {struct v} : t :=
  if v is MX i x v then MX i (oppC x) (oppM v) else MO.

(* Addition *)
Fixpoint addM v w {struct v} : t :=
  if v is MX i x v then
    (* addM_X i x w = addM (MX i x v) w *)
    (fix addM_X i x w {struct w} : t :=
       if w is MX j y w then
         match Z.pos_sub i j with
         | Zpos k => MX j y (addM_X k x w)
         | Z0 => mkMX i (addC x y) (addM v w)
         | Zneg k => MX i x (addM v (MX k y w))
         end
       else MX i x v) i x w
  else w.

(* Scale *)
Fixpoint scaleM x v {struct v} : t :=
  if v is MX i y v then mkMX i (mulC x y) (scaleM x v) else MO.

End OpsDef.

(***********************)
(* Evaluation of Mod.t *)
(***********************)
Section EvalSemiModule.
Context (C : Type) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (addC mulC : C -> C -> C).
Context (R : pzSemiRingType) (U : lSemiModType R).
Context (CtoR : C -> R) (vm : positive -> U).
Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).

Abbreviation t := (t C).
Abbreviation mkMinj := (@mkMinj C).
Abbreviation mkMX := (@mkMX C eqbC zeroC).
Abbreviation mkXi := (@mkXi C oneC).
Abbreviation addM := (@addM C eqbC zeroC addC).
Abbreviation scaleM := (@scaleM C eqbC zeroC mulC).

Implicit Types (s : positive) (u v : t).

Fixpoint evalM s v : U :=
  if v is MX i x v then
    let s' := Pos.add i s in CtoR x *: vm (Pos.pred s') + evalM s' v
  else 0.

Lemma congr_eval s u v : eqbM eqbC u v -> evalM s u = evalM s v.
Proof.
elim: u v s => [|i x u IHu] [|j y v] s//=.
by move=> /and3P[/Pos.eqb_eq-> /eqbCsound-> /IHu->].
Qed.

Lemma eval_mkMinj s j v : evalM s (mkMinj j v) = evalM (Pos.add j s) v.
Proof. by case: v => //= i x v; rewrite Pos.add_assoc (Pos.add_comm i). Qed.

Lemma eval_mkMX s i x v :
  evalM s (mkMX i x v) =
    CtoR x *: vm (Pos.pred (Pos.add i s)) + evalM (Pos.add i s) v.
Proof.
rewrite /mkMX; case: ifP => [/eqbCsound->|//].
by rewrite CtoR_0 scale0r add0r eval_mkMinj.
Qed.

Lemma eval_mkX s i : evalM s (mkXi i) = vm (Pos.pred (Pos.add i s)).
Proof. by rewrite /= CtoR_1 scale1r addr0. Qed.

Lemma evalDM s v w : evalM s (addM v w) = evalM s v + evalM s w.
Proof.
elim: v w s => [|i x v IHv] w s/=; first by rewrite add0r.
elim: w s i => [|j y w IHw] s i; first by rewrite addr0.
have [{}i->|{}j->|->]/= := Z_pos_subP.
- by rewrite IHw Pos.add_assoc (Pos.add_comm i) addrCA.
- by rewrite IHv/= Pos.add_assoc (Pos.add_comm i j) !addrA.
- by rewrite eval_mkMX CtoR_D IHv scalerDl addrACA.
Qed.

Lemma eval_scaleM s x v : evalM s (scaleM x v) = CtoR x *: evalM s v.
Proof.
elim: v s => [|i y v IHv] s/=; first by rewrite scaler0.
by rewrite eval_mkMX IHv CtoR_M -scalerA -scalerDr.
Qed.

End EvalSemiModule.

Section EvalModule.
Context (C : Type) (eqbC : C -> C -> bool) (oppC : C -> C).
Context (R : pzRingType) (U : lmodType R).
Context (CtoR : C -> R) (vm : positive -> U).
Context (CtoR_N : {morph CtoR : x / oppC x >-> - x}).

Abbreviation t := (t C).
Abbreviation oppM := (@oppM C oppC).
Abbreviation evalM := (@evalM C R U CtoR vm).

Implicit Types (s : positive) (u v : t).

Lemma evalNM s v : evalM s (oppM v) = - evalM s v.
Proof.
elim: v s => [|i x v IHv] s/=; first by rewrite oppr0.
by rewrite CtoR_N scaleNr IHv opprD.
Qed.

End EvalModule.

End Mod.
