From HB Require Import structures.
From Stdlib Require Import BinPos BinNat BinInt.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import bigop nmodule rings_modules_and_algebras ssrint.
From mathcomp Require Import ssrZ cring_base ncring_base ring_base module_base.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.

Local Open Scope ring_scope.

Import GRing.Theory.

Module RingSyntax.
Section RingSyntax.

Context (C : Type).

Inductive t : Type :=
  | Zero : t
  | One : t
  | Const : C -> t
  | Var : positive -> t
  | Add : t -> t -> t
  | Mul : t -> t -> t
  | Opp : t -> t
  | Pow : t -> N -> t.

Context (R : Type).
Context (zeroR oneR : R) (addR mulR : R -> R -> R) (oppR : R -> R).
Context (powR : R -> N -> R).
Context (CtoR : C -> R) (vm : positive -> R).

Fixpoint eval (e : t) {struct e} : R :=
  match e with
  | Zero => zeroR
  | One => oneR
  | Const c => CtoR c
  | Var j => vm j
  | Add e1 e2 => addR (eval e1) (eval e2)
  | Mul e1 e2 => mulR (eval e1) (eval e2)
  | Opp e1 => oppR (eval e1)
  | Pow e1 n => powR (eval e1) n
  end.

End RingSyntax.
End RingSyntax.

Module ModuleSyntax.
Section ModuleSyntax.

Context (R : Type).

Inductive t : Type :=
  | Zero : t
  | Var : positive -> t
  | Add : t -> t -> t
  | Opp : t -> t
  | Scale : R -> t -> t.

Context (U : Type).
Context (zeroU : U) (addU : U -> U -> U) (oppU : U -> U) (scaleU : R -> U -> U).
Context (vm : positive -> U).

Fixpoint eval (e : t) {struct e} : U :=
  match e with
  | Zero => zeroU
  | Var j => vm j
  | Add e1 e2 => addU (eval e1) (eval e2)
  | Opp e1 => oppU (eval e1)
  | Scale x e1 => scaleU x (eval e1)
  end.

End ModuleSyntax.
End ModuleSyntax.

Module AlgebraSyntax.
Section AlgebraSyntax.

Context (R : Type).

Inductive t : Type :=
  | Zero : t
  | One : t
  | Var : positive -> t
  | Add : t -> t -> t
  | Mul : t -> t -> t
  | Opp : t -> t
  | Scale : R -> t -> t
  | Pow : t -> N -> t.

Context (A : Type).
Context (zeroA oneA : A) (addA mulA : A -> A -> A) (oppA : A -> A).
Context (scaleA : R -> A -> A) (powA : A -> N -> A) (vm : positive -> A).

Fixpoint eval (e : t) {struct e} : A :=
  match e with
  | Zero => zeroA
  | One => oneA
  | Var j => vm j
  | Add e1 e2 => addA (eval e1) (eval e2)
  | Mul e1 e2 => mulA (eval e1) (eval e2)
  | Opp e1 => oppA (eval e1)
  | Scale x e => scaleA x (eval e)
  | Pow e1 n => powA (eval e1) n
  end.

End AlgebraSyntax.
End AlgebraSyntax.

(* Commutative semirings *)
Module CSemiRing.
Import CPol.

Section CSemiRing.
Context (C : Type) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (addC mulC : C -> C -> C).
Context (R : pzSemiRingType) (CtoR : C -> R) (vm : positive -> R).
Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).
Context (comm_vm : forall x i, GRing.comm x (vm i)).

Notation t := (t C).
Notation zeroP := (@zeroP C zeroC).
Notation oneP := (@oneP C oneC).
Notation mkPinjS := (@mkPinjS C).
Notation mkPinjX := (@mkPinjX C eqbC zeroC).
Notation mkXi := (@mkXi C zeroC oneC).
Notation addPC := (@addPC C addC).
Notation addPX := (@addPX C eqbC zeroC).
Notation addPIX := (@addPIX C eqbC zeroC addC).
Notation addP := (@addP C eqbC zeroC addC).
Notation mulPC := (@mulPC C eqbC zeroC oneC mulC).
Notation mulCP := (@mulCP C eqbC zeroC oneC mulC).
Notation mulPI := (@mulPI C eqbC zeroC oneC mulC).
Notation mulPIX := (@mulPIX C eqbC zeroC oneC addC mulC).
Notation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Notation powPpos := (@powPpos C eqbC zeroC oneC addC mulC).
Notation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Notation evalP := (evalP CtoR vm +%R *%R (@GRing.exp R)).

Implicit Types (s : positive) (P Q : t).

(* Normalisation *)
Definition norm :=
  RingSyntax.eval zeroP oneP addP mulP (fun=> zeroP) powPN (@Pc C) mkXi.

Definition eval_aux s :=
  @RingSyntax.eval C R 0 1 +%R *%R (fun=> 0) (fun x n => x ^+ N.to_nat n)
    CtoR (fun i => vm (Pos.pred (Pos.add i s))).
Definition eval :=
  @RingSyntax.eval C R 0 1 +%R *%R (fun=> 0) (fun x n => x ^+ N.to_nat n)
    CtoR vm.

Lemma eval_norm_aux s pe : evalP s (norm pe) = eval_aux s pe.
Proof.
elim: pe => //=.
- by move=> p; rewrite eval_mkXi.
- by move=> ? <- ? <-; rewrite evalDP.
- by move=> ? <- ? <-; rewrite evalMP.
by move=> ? <- ?; rewrite evalXPN.
Qed. 

Lemma eval_norm pe : evalP 1 (norm pe) = eval pe.
Proof.
rewrite eval_norm_aux; elim: pe => //=.
- by move => ?; rewrite Pos.add_1_r Pos.pred_succ.
- by move=> ? -> ? ->.
- by move=> ? -> ? ->.
by move=> ? ->.
Qed.

Lemma sound pel per : eqbP eqbC (norm pel) (norm per) -> eval pel = eval per.
Proof. by move/(congr_eval vm eqbCsound 1); rewrite 2!eval_norm. Qed.

End CSemiRing.

Lemma soundN (R : comPzSemiRingType) (vm : positive -> R) pel per :
  eqbP N.eqb (norm N.eqb 0%num N.one N.add N.mul pel)
    (norm N.eqb 0%num N.one N.add N.mul per) ->
  RingSyntax.eval 0 1 +%R  *%R (fun=> 0) (fun x n => x ^+ N.to_nat n)
    (fun n => (N.to_nat n)%:R) vm pel =
  RingSyntax.eval 0 1 +%R  *%R (fun=> 0) (fun x n => x ^+ N.to_nat n)
    (fun n => (N.to_nat n)%:R) vm per.
Proof.
apply: sound => //.
- by move=> n m /N.eqb_spec ->.
- by move=> ? ?; rewrite 2!rmorphD.
- by move=> ? ?; rewrite 2!rmorphM.
by move=> ? ?; apply: mulrC.
Qed.

End CSemiRing.

(* Commutative rings *)
Module CRing.
Import CPol.

Section CRing.
Context (C : Type) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (oppC : C -> C) (addC mulC : C -> C -> C).
Context (R : pzRingType) (CtoR : C -> R) (vm : positive -> R).
Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_N : {morph CtoR : x / oppC x >-> - x}).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).
Context (vm_comm : forall x i, GRing.comm x (vm i)).

Notation t := (t C).
Notation zeroP := (@zeroP C zeroC).
Notation oneP := (@oneP C oneC).
Notation mkXi := (@mkXi C zeroC oneC).
Notation oppP := (@oppP C oppC).
Notation addP := (@addP C eqbC zeroC addC).
Notation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Notation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Notation evalP := (evalP CtoR vm +%R *%R (@GRing.exp R)).

Arguments CPol.evalP : simpl never.

(* Normalisation *)
Definition norm :=
  RingSyntax.eval zeroP oneP addP mulP oppP powPN (@Pc C) mkXi.

Definition eval_aux s :=
  @RingSyntax.eval C R 0 1 +%R *%R -%R (fun x n => x ^+ N.to_nat n)
    CtoR (fun i => vm (Pos.pred (Pos.add i s))).
Definition eval :=
  @RingSyntax.eval C R 0 1 +%R *%R -%R (fun x n => x ^+ N.to_nat n) CtoR vm.

Lemma eval_norm_aux s pe : evalP s (norm pe) = eval_aux s pe.
Proof.
elim: pe => //=.
- by move=> p; rewrite eval_mkXi.
- by move=> ? <- ? <-; rewrite evalDP.
- by move=> ? <- ? <-; rewrite evalMP.
- by move=> ? <-; rewrite evalNP.
by move=> ? <- ?; rewrite evalXPN.
Qed.

Lemma eval_norm pe : evalP 1 (norm pe) = eval pe.
Proof.
rewrite eval_norm_aux; elim: pe => //=.
- by move => ?; rewrite Pos.add_1_r Pos.pred_succ.
- by move=> ? -> ? ->.
- by move=> ? -> ? ->.
- by move=> ? ->.
by move=> ? ->.
Qed.

Lemma sound pel per : eqbP eqbC (norm pel) (norm per) -> eval pel = eval per.
Proof. by move/(congr_eval vm eqbCsound 1); rewrite 2!eval_norm. Qed.

End CRing.

Lemma soundZ (R : comPzRingType) (vm : positive -> R) pel per :
  eqbP Z.eqb (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul pel)
    (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul per) ->
  RingSyntax.eval 0 1 +%R *%R -%R (fun x n => x ^+ N.to_nat n)
    (fun n => (int_of_Z n)%:~R) vm pel =
  RingSyntax.eval 0 1 +%R *%R -%R (fun x n => x ^+ N.to_nat n)
    (fun n => (int_of_Z n)%:~R) vm per.
Proof.
apply: sound => //.
- by move=> n m /Z.eqb_spec ->.
- by move=> ?; rewrite 2!rmorphN.
- by move=> ? ?; rewrite 2!rmorphD.
- by move=> ? ?; rewrite 2!rmorphM.
by move=> ? ?; apply: mulrC.
Qed.

End CRing.

(* Non-commutative semirings *)
Module NCSemiRing.
Import NCPol.

Section NCSemiRing.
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
Notation evalP := (@evalP C R CtoR vm).

Implicit Types (P Q : t).

Definition norm :=
  RingSyntax.eval zeroP oneP addP mulP (fun=> zeroP) powPN (@Pc C) mkXi.

Definition eval :=
  @RingSyntax.eval C R 0 1 +%R *%R (fun=> 0) (fun x n => x ^+ N.to_nat n)
    CtoR vm.

Lemma eval_norm pe : evalP (norm pe) = eval pe.
Proof.
elim: pe => //.
- by move=> ?; rewrite eval_mkXi.
- by move=> /= ? <- ? <-; rewrite evalDP.
- by move=> /= ? <- ? <-; rewrite evalMP.
by move=> /= ? <- ?; rewrite evalXPN.
Qed. 

Lemma sound pel per : eqbP eqbC (norm pel) (norm per) -> eval pel = eval per.
Proof. by move/(congr_eval vm eqbCsound); rewrite 2!eval_norm. Qed.

End NCSemiRing.

Lemma soundN (R : pzSemiRingType) (vm : positive -> R) pel per :
  eqbP N.eqb (norm N.eqb 0%num N.one N.add N.mul pel)
    (norm N.eqb 0%num N.one N.add N.mul per) ->
  RingSyntax.eval 0 1 +%R  *%R (fun=> 0) (fun x n => x ^+ N.to_nat n)
    (fun n => (N.to_nat n)%:R) vm pel =
  RingSyntax.eval 0 1 +%R  *%R (fun=> 0) (fun x n => x ^+ N.to_nat n)
    (fun n => (N.to_nat n)%:R) vm per.
Proof.
apply: sound => //.
- by move=> n m /N.eqb_spec ->.
- by move=> ? ?; rewrite 2!rmorphD.
- by move=> ? ?; rewrite 2!rmorphM.
by move=> i c; exact/commr_nat.
Qed.

End NCSemiRing.

(* Non-commutative rings *)
Module NCRing.
Import NCPol.

Section NCRing.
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

Implicit Types (P Q : t).

Definition norm := RingSyntax.eval zeroP oneP addP mulP oppP powPN (@Pc C) mkXi.

Definition eval :=
      @RingSyntax.eval C R 0 1 +%R *%R -%R (fun x n => x ^+ N.to_nat n) CtoR vm.

Lemma eval_norm pe : evalP (norm pe) = eval pe.
Proof.
elim: pe => //.
- by move=> ?; rewrite eval_mkXi.
- by move=> /= ? <- ? <-; rewrite evalDP.
- by move=> /= ? <- ? <-; rewrite evalMP.
- by move=> /= ? <-; rewrite evalNP.
by move=> /= ? <- ?; rewrite evalXPN.
Qed. 

Lemma sound pel per : eqbP eqbC (norm pel) (norm per) -> eval pel = eval per.
Proof. by move/(congr_eval vm eqbCsound); rewrite 2!eval_norm. Qed.

End NCRing.

End NCRing.

(* Non-commutative semialgebra *)
Module SemiAlgebra.
Section SemiAlgebra.
Context (C : Type) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (addC mulC : C -> C -> C).
Context (R : pzSemiRingType) (CtoR : C -> R) (vmR : positive -> R).
Context (A : pzSemiAlgType R) (vmA : positive -> A).
Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).

(* Commutative polynomials *)
Notation CPol := (CPol.t C).
Notation eqbCP := (@CPol.eqbP C eqbC).
Notation mkCXi := (@CPol.mkXi C zeroC oneC).
Notation zeroCP := (@CPol.zeroP C zeroC).
Notation oneCP := (@CPol.oneP C oneC).
Notation addCP := (@CPol.addP C eqbC zeroC addC).
Notation mulCP := (@CPol.mulP C eqbC zeroC oneC addC mulC).
Notation powCPN := (@CPol.powPN C eqbC zeroC oneC addC mulC).
Notation evalCP := (@CPol.evalP C R CtoR vmR +%R *%R (@GRing.exp R) 1).

(* Non-commutative polynomials over commutative polynomials *)
Notation Pol := (NCPol.t CPol).
Notation eqbNP := (@NCPol.eqbP CPol eqbCP).
Notation Pc := (fun c => @NCPol.Pc CPol (@CPol.Pc C c)).
Notation mkNXi := (@NCPol.mkXi CPol zeroCP oneCP).
Notation zeroNP := (@NCPol.zeroP CPol zeroCP).
Notation oneNP := (@NCPol.oneP CPol oneCP).
Notation addNP := (@NCPol.addP CPol eqbCP zeroCP addCP).
Notation mulCNP := (@NCPol.mulCP CPol eqbCP zeroCP oneCP mulCP).
Notation mulNP := (@NCPol.mulP CPol eqbCP zeroCP oneCP addCP mulCP).
Notation powNPN := (@NCPol.powPN CPol eqbCP zeroCP oneCP addCP mulCP).
Notation evalNP := (@NCPol.evalP CPol A (fun e => (evalCP e)%:A) vmA).

Implicit Types (P Q : Pol).

Let eqbCPeq (P Q : CPol) : eqbCP P Q -> evalCP P = evalCP Q.
Proof. exact: CPol.congr_eval. Qed.

Lemma evalCPE (P : CPol) :
  (evalCP P)%:A =
  CPol.evalP (fun c => (CtoR c)%:A) (fun i => (vmR i)%:A)
    +%R *%R (@GRing.exp A) 1 P.
Proof.
elim: P xH => //= i j P IHP Q IHQ s.
by rewrite -!in_algE rmorphD rmorphM rmorphXn/= IHP IHQ.
Qed.

Lemma evalCMP (P Q : CPol) :
  (evalCP (mulCP P Q))%:A = (evalCP P * evalCP Q)%:A :> A.
Proof.
rewrite -!in_algE rmorphM/= 3!evalCPE CPol.evalMP//=.
- by move=> ? ? /eqbCsound->.
- by rewrite CtoR_0 scale0r.
- by rewrite CtoR_1 scale1r.
- by move=> ? ?; rewrite CtoR_D scalerDl.
- by move=> ? ?; rewrite CtoR_M -scalerA mulr_algl.
by move=> ? ?; rewrite /GRing.comm -scalerAl -scalerAr mul1r mulr1.
Qed.

Lemma evalDP P Q : evalNP (addNP P Q) = evalNP P + evalNP Q.
Proof.
apply/NCPol.evalDP => //.
- by move => c c' /eqbCPeq->.
- by rewrite CPol.eval0P// scale0r.
by move=> ? ?; rewrite CPol.evalDP // scalerDl.
Qed.

Lemma evalMCP (P : CPol) Q : evalNP (mulCNP P Q) = evalCP P *: evalNP Q.
Proof.
rewrite NCPol.evalMCP ?mulr_algl//.
- by move=> c c' /eqbCPeq->.
- by rewrite CPol.eval0P// scale0r.
- by rewrite CPol.eval1P// scale1r.
- by move=> ? ?; rewrite evalCMP -in_algE rmorphM.
by move=> ? ?; rewrite /GRing.comm -scalerAr mulr1 mulr_algl.
Qed.

Lemma evalMP P Q : evalNP (mulNP P Q) = evalNP P * evalNP Q.
Proof.
apply/NCPol.evalMP => //.
- by move=> c c' /eqbCPeq->.
- by rewrite CPol.eval0P// scale0r.
- by rewrite CPol.eval1P// scale1r.
- by move=> ? ?; rewrite CPol.evalDP// scalerDl.
- by move=> ? ?; rewrite evalCMP -in_algE rmorphM.
by move=> ? ?; rewrite /GRing.comm -scalerAr mulr1 mulr_algl.
Qed.

Lemma evalXPN P n : evalNP (powNPN P n) = evalNP P ^+ N.to_nat n.
Proof.
rewrite NCPol.evalXPN //=.
- by move=> c c' /eqbCPeq->.
- by rewrite CPol.eval0P// scale0r.
- by rewrite CPol.eval1P// scale1r.
- by move=> ? ?; rewrite CPol.evalDP// scalerDl.
- by move=> ? ?; rewrite evalCMP -in_algE rmorphM.
by move=> ? ?; rewrite /GRing.comm -scalerAr mulr1 mulr_algl.
Qed.

Definition norm :=
  @AlgebraSyntax.eval (RingSyntax.t C) Pol
    zeroNP oneNP addNP mulNP (fun => zeroNP)
    (fun e => mulCNP (@CSemiRing.norm C eqbC zeroC oneC addC mulC e))
    powNPN mkNXi.

Definition eval :=
  @AlgebraSyntax.eval (RingSyntax.t C) A
    0 1 +%R *%R (fun=> 0) (fun c a => @CSemiRing.eval C R CtoR vmR c *: a)
    (fun x n => x ^+ N.to_nat n) vmA.

Lemma eval_norm pe : evalNP (norm pe) = eval pe.
Proof.
elim: pe => //=.
- by rewrite NCPol.eval0P// CPol.eval0P// scale0r.
- by rewrite NCPol.eval1P// CPol.eval1P// scale1r.
- move=> ?.
  by rewrite NCPol.eval_mkXi// (CPol.eval0P, CPol.eval1P)// (scale0r, scale1r).
- by move=> ? <- ? <-; rewrite evalDP.
- by move=> ? <- ? <-; rewrite evalMP.
- by rewrite NCPol.eval0P// CPol.eval0P// scale0r.
- move=> e ? <-; rewrite evalMCP -mulr_algl evalCPE CSemiRing.eval_norm//.
  + by move=> ? ? /eqbCsound->.
  + by rewrite CtoR_0 scale0r.
  + by rewrite CtoR_1 scale1r.
  + by move=> ? ?; rewrite CtoR_D scalerDl.
  + by move=> ? ?; rewrite CtoR_M -scalerA mulr_algl.
  + by move=> ? ?; rewrite /GRing.comm -scalerAl -scalerAr mul1r mulr1.
  rewrite -[RHS]mulr_algl; congr *%R.
  elim: e => //=[||? -> ? ->|? -> ? ->|_ _|? -> ?].
  + by rewrite scale0r.
  + by rewrite scale1r.
  + by rewrite scalerDl.
  + by rewrite -[RHS]in_algE rmorphM.
  + by rewrite scale0r.
  by rewrite -[RHS]in_algE rmorphXn.
by move=> ? <- ?; rewrite evalXPN.
Qed. 

Lemma sound pel per : eqbNP (norm pel) (norm per) -> eval pel = eval per.
Proof.
rewrite -!eval_norm => /(NCPol.congr_eval vmA); apply.
by move=> c c' /(CPol.congr_eval vmR eqbCsound) ->.
Qed.

End SemiAlgebra.

Lemma soundN (R : pzSemiRingType) (A : pzSemiAlgType R)
  (vmR : positive -> R) (vmA : positive -> A)
  (pel per : AlgebraSyntax.t (RingSyntax.t N)) :
  NCPol.eqbP (CPol.eqbP N.eqb) (norm N.eqb 0%num N.one N.add N.mul pel)
    (norm N.eqb 0%num N.one N.add N.mul per) ->
  eval (fun n => (N.to_nat n)%:R) vmR vmA pel =
    eval (fun n => (N.to_nat n)%:R) vmR vmA per.
Proof.
apply: sound => //.
- by move=> n m /N.eqb_spec ->.
- by move=> ? ?; rewrite 2!rmorphD.
by move=> ? ?; rewrite 2!rmorphM.
Qed.

End SemiAlgebra.

(* Non-commutative algebra *)
Module Algebra.
Section Algebra.
Context (C : Type) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (oppC : C -> C) (addC mulC : C -> C -> C).
Context (R : pzRingType) (CtoR : C -> R) (vmR : positive -> R).
Context (A : pzAlgType R) (vmA : positive -> A).
Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_N : {morph CtoR : x / oppC x >-> - x}).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).

(* Commutative polynomials *)
Notation CPol := (CPol.t C).
Notation eqbCP := (@CPol.eqbP C eqbC).
Notation mkCXi := (@CPol.mkXi C zeroC oneC).
Notation zeroCP := (@CPol.zeroP C zeroC).
Notation oneCP := (@CPol.oneP C oneC).
Notation oppCP := (@CPol.oppP C oppC).
Notation addCP := (@CPol.addP C eqbC zeroC addC).
Notation mulCP := (@CPol.mulP C eqbC zeroC oneC addC mulC).
Notation powCPN := (@CPol.powPN C eqbC zeroC oneC addC mulC).
Notation evalCP := (@CPol.evalP C R CtoR vmR +%R *%R (@GRing.exp R) 1).

(* Non-commutative polynomials over commutative polynomials *)
Notation Pol := (NCPol.t CPol).
Notation eqbNP := (@NCPol.eqbP CPol eqbCP).
Notation Pc := (fun c => @NCPol.Pc CPol (@CPol.Pc C c)).
Notation mkNXi := (@NCPol.mkXi CPol zeroCP oneCP).
Notation zeroNP := (@NCPol.zeroP CPol zeroCP).
Notation oneNP := (@NCPol.oneP CPol oneCP).
Notation oppNP := (@NCPol.oppP CPol oppCP).
Notation addNP := (@NCPol.addP CPol eqbCP zeroCP addCP).
Notation mulCNP := (@NCPol.mulCP CPol eqbCP zeroCP oneCP mulCP).
Notation mulNP := (@NCPol.mulP CPol eqbCP zeroCP oneCP addCP mulCP).
Notation powNPN := (@NCPol.powPN CPol eqbCP zeroCP oneCP addCP mulCP).
Notation evalNP := (@NCPol.evalP CPol A (fun e => (evalCP e)%:A) vmA).

Implicit Types (P Q : Pol).

Definition norm :=
  @AlgebraSyntax.eval (RingSyntax.t C) Pol
    zeroNP oneNP addNP mulNP oppNP
    (fun e => mulCNP (@CSemiRing.norm C eqbC zeroC oneC addC mulC e))
    powNPN mkNXi.

Definition eval :=
  @AlgebraSyntax.eval (RingSyntax.t C) A
    0 1 +%R *%R -%R (fun c a => @CSemiRing.eval C R CtoR vmR c *: a)
    (fun x n => x ^+ N.to_nat n) vmA.

Lemma eval_norm pe : evalNP (norm pe) = eval pe.
Proof.
elim: pe => //=.
- by rewrite NCPol.eval0P// CPol.eval0P// scale0r.
- by rewrite NCPol.eval1P// CPol.eval1P// scale1r.
- move=> ?.
  by rewrite NCPol.eval_mkXi// (CPol.eval0P, CPol.eval1P)// (scale0r, scale1r).
- by move=> ? <- ? <-; rewrite SemiAlgebra.evalDP.
- by move=> ? <- ? <-; rewrite SemiAlgebra.evalMP.
- by move=> ? <-; rewrite NCPol.evalNP// => ?; rewrite CPol.evalNP// scaleNr.
- move=> e ? <-; rewrite SemiAlgebra.evalMCP// -mulr_algl.
  rewrite SemiAlgebra.evalCPE CSemiRing.eval_norm//.
  + by move=> ? ? /eqbCsound->.
  + by rewrite CtoR_0 scale0r.
  + by rewrite CtoR_1 scale1r.
  + by move=> ? ?; rewrite CtoR_D scalerDl.
  + by move=> ? ?; rewrite CtoR_M -scalerA mulr_algl.
  + by move=> ? ?; rewrite /GRing.comm -scalerAl -scalerAr mul1r mulr1.
  rewrite -[RHS]mulr_algl; congr *%R.
  elim: e => //=[||? -> ? ->|? -> ? ->|_ _|? -> ?].
  + by rewrite scale0r.
  + by rewrite scale1r.
  + by rewrite scalerDl.
  + by rewrite -[RHS]in_algE rmorphM.
  + by rewrite scale0r.
  by rewrite -[RHS]in_algE rmorphXn.
by move=> ? <- ?; rewrite SemiAlgebra.evalXPN.
Qed. 

Lemma sound pel per : eqbNP (norm pel) (norm per) -> eval pel = eval per.
Proof.
rewrite -!eval_norm => /(NCPol.congr_eval vmA); apply.
by move=> c c' /(CPol.congr_eval vmR eqbCsound) ->.
Qed.

End Algebra.

Lemma soundZ (R : pzRingType) (A : pzAlgType R)
  (vmR : positive -> R) (vmA : positive -> A)
  (pel per : AlgebraSyntax.t (RingSyntax.t Z)) :
  NCPol.eqbP (CPol.eqbP Z.eqb) (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul pel)
    (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul per) ->
  eval (fun n => (int_of_Z n)%:~R) vmR vmA pel =
    eval (fun n => (int_of_Z n)%:~R) vmR vmA per.
Proof.
apply: sound => //.
- by move=> n m /Z.eqb_spec ->.
- by move=> ?; rewrite 2!rmorphN.
- by move=> ? ?; rewrite 2!rmorphD.
by move=> ? ?; rewrite 2!rmorphM.
Qed.

End Algebra.
