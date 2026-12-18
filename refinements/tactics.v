From elpi Require Import elpi.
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

Module VarMap.
Section VarMap.

Context (T : Type) (default : T).

Inductive t : Type :=
  | Nil : t
  | Branch : T -> t -> t -> t.

Fixpoint find (map : t) (p : positive) : T :=
  match map, p with
  | Nil, _ => default
  | Branch x _ _, xH => x
  | Branch _ map _, xO p => find map p
  | Branch _ _ map, xI p => find map p
  end.

End VarMap.
End VarMap.

Module RingSyntax.
Section RingSyntax.

Context (C : Type).

Inductive t : Type :=
  | Zero : t
  | One : t
  | Add : t -> t -> t
  | Mul : t -> t -> t
  | Opp : t -> t
  | Pow : t -> N -> t
  | Const : C -> t
  | Var : positive -> t.

Context (R : Type).
Context (zeroR oneR : R) (addR mulR : R -> R -> R) (oppR : R -> R).
Context (powR : R -> N -> R).
Context (CtoR : C -> R) (vm : positive -> R).

Fixpoint eval (e : t) {struct e} : R :=
  match e with
  | Zero => zeroR
  | One => oneR
  | Add e1 e2 => addR (eval e1) (eval e2)
  | Mul e1 e2 => mulR (eval e1) (eval e2)
  | Opp e1 => oppR (eval e1)
  | Pow e1 n => powR (eval e1) n
  | Const c => CtoR c
  | Var j => vm j
  end.

End RingSyntax.
End RingSyntax.

Module ModuleSyntax.
Section ModuleSyntax.

Context (R : Type).

Inductive t : Type :=
  | Zero : t
  | Add : t -> t -> t
  | Opp : t -> t
  | Scale : R -> t -> t
  | Var : positive -> t.

Context (U : Type).
Context (zeroU : U) (addU : U -> U -> U) (oppU : U -> U) (scaleU : R -> U -> U).
Context (vm : positive -> U).

Fixpoint eval (e : t) {struct e} : U :=
  match e with
  | Zero => zeroU
  | Add e1 e2 => addU (eval e1) (eval e2)
  | Opp e1 => oppU (eval e1)
  | Scale x e1 => scaleU x (eval e1)
  | Var j => vm j
  end.

End ModuleSyntax.
End ModuleSyntax.

Module AlgebraSyntax.
Section AlgebraSyntax.

Context (R : Type).

Inductive t : Type :=
  | Zero : t
  | One : t
  | Add : t -> t -> t
  | Mul : t -> t -> t
  | Opp : t -> t
  | Scale : R -> t -> t
  | Pow : t -> N -> t
  | Var : positive -> t.

Context (A : Type).
Context (zeroA oneA : A) (addA mulA : A -> A -> A) (oppA : A -> A).
Context (scaleA : R -> A -> A) (powA : A -> N -> A) (vm : positive -> A).

Fixpoint eval (e : t) {struct e} : A :=
  match e with
  | Zero => zeroA
  | One => oneA
  | Add e1 e2 => addA (eval e1) (eval e2)
  | Mul e1 e2 => mulA (eval e1) (eval e2)
  | Opp e1 => oppA (eval e1)
  | Scale x e => scaleA x (eval e)
  | Pow e1 n => powA (eval e1) n
  | Var j => vm j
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

Lemma eval_norm_aux s e : evalP s (norm e) = eval_aux s e.
Proof.
elim: e => //=.
- by move=> ? <- ? <-; rewrite evalDP.
- by move=> ? <- ? <-; rewrite evalMP.
- by move=> ? <- ?; rewrite evalXPN.
by move=> ?; rewrite eval_mkXi.
Qed.

Lemma eval_norm e : evalP 1 (norm e) = eval e.
Proof.
rewrite eval_norm_aux; elim: e => //=.
- by move=> ? -> ? ->.
- by move=> ? -> ? ->.
- by move=> ? ->.
by move => ?; rewrite Pos.add_1_r Pos.pred_succ.
Qed.

Lemma sound lhs rhs : eqbP eqbC (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof. by move/(congr_eval vm eqbCsound 1); rewrite 2!eval_norm. Qed.

End CSemiRing.

Lemma soundN (R : comPzSemiRingType) (vm : positive -> R) lhs rhs :
  eqbP N.eqb (norm N.eqb N0 N.one N.add N.mul lhs)
    (norm N.eqb N0 N.one N.add N.mul rhs) ->
  RingSyntax.eval 0 1 +%R  *%R (fun=> 0) (fun x n => x ^+ N.to_nat n)
    (fun n => (N.to_nat n)%:R) vm lhs =
  RingSyntax.eval 0 1 +%R  *%R (fun=> 0) (fun x n => x ^+ N.to_nat n)
    (fun n => (N.to_nat n)%:R) vm rhs.
Proof.
apply: sound => //.
- by move=> n m /N.eqb_eq ->.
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

Lemma eval_norm_aux s e : evalP s (norm e) = eval_aux s e.
Proof.
elim: e => //=.
- by move=> ? <- ? <-; rewrite evalDP.
- by move=> ? <- ? <-; rewrite evalMP.
- by move=> ? <-; rewrite evalNP.
- by move=> ? <- ?; rewrite evalXPN.
by move=> ?; rewrite eval_mkXi.
Qed.

Lemma eval_norm e : evalP 1 (norm e) = eval e.
Proof.
rewrite eval_norm_aux; elim: e => //=.
- by move=> ? -> ? ->.
- by move=> ? -> ? ->.
- by move=> ? ->.
- by move=> ? ->.
by move => ?; rewrite Pos.add_1_r Pos.pred_succ.
Qed.

Lemma sound lhs rhs : eqbP eqbC (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof. by move/(congr_eval vm eqbCsound 1); rewrite 2!eval_norm. Qed.

End CRing.

Lemma soundZ (R : comPzRingType) (vm : positive -> R) lhs rhs :
  eqbP Z.eqb (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul lhs)
    (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul rhs) ->
  RingSyntax.eval 0 1 +%R *%R -%R (fun x n => x ^+ N.to_nat n)
    (fun n => (int_of_Z n)%:~R) vm lhs =
  RingSyntax.eval 0 1 +%R *%R -%R (fun x n => x ^+ N.to_nat n)
    (fun n => (int_of_Z n)%:~R) vm rhs.
Proof.
apply: sound => //.
- by move=> n m /Z.eqb_eq ->.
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

Lemma eval_norm e : evalP (norm e) = eval e.
Proof.
elim: e => //.
- by move=> /= ? <- ? <-; rewrite evalDP.
- by move=> /= ? <- ? <-; rewrite evalMP.
- by move=> /= ? <- ?; rewrite evalXPN.
by move=> ?; rewrite eval_mkXi.
Qed.

Lemma sound lhs rhs : eqbP eqbC (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof. by move/(congr_eval vm eqbCsound); rewrite 2!eval_norm. Qed.

End NCSemiRing.

Lemma soundN (R : pzSemiRingType) (vm : positive -> R) lhs rhs :
  eqbP N.eqb (norm N.eqb N0 N.one N.add N.mul lhs)
    (norm N.eqb N0 N.one N.add N.mul rhs) ->
  RingSyntax.eval 0 1 +%R  *%R (fun=> 0) (fun x n => x ^+ N.to_nat n)
    (fun n => (N.to_nat n)%:R) vm lhs =
  RingSyntax.eval 0 1 +%R  *%R (fun=> 0) (fun x n => x ^+ N.to_nat n)
    (fun n => (N.to_nat n)%:R) vm rhs.
Proof.
apply: sound => //.
- by move=> n m /N.eqb_eq ->.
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

Lemma eval_norm e : evalP (norm e) = eval e.
Proof.
elim: e => //.
- by move=> /= ? <- ? <-; rewrite evalDP.
- by move=> /= ? <- ? <-; rewrite evalMP.
- by move=> /= ? <-; rewrite evalNP.
- by move=> /= ? <- ?; rewrite evalXPN.
by move=> ?; rewrite eval_mkXi.
Qed.

Lemma sound lhs rhs : eqbP eqbC (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof. by move/(congr_eval vm eqbCsound); rewrite 2!eval_norm. Qed.

End NCRing.

Lemma soundZ (R : pzRingType) (vm : positive -> R) lhs rhs :
  eqbP Z.eqb (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul lhs)
    (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul rhs) ->
  RingSyntax.eval 0 1 +%R *%R -%R (fun x n => x ^+ N.to_nat n)
    (fun n => (int_of_Z n)%:~R) vm lhs =
  RingSyntax.eval 0 1 +%R *%R -%R (fun x n => x ^+ N.to_nat n)
    (fun n => (int_of_Z n)%:~R) vm rhs.
Proof.
apply: sound => //.
- by move=> n m /Z.eqb_eq ->.
- by move=> ?; rewrite 2!rmorphN.
- by move=> ? ?; rewrite 2!rmorphD.
- by move=> ? ?; rewrite 2!rmorphM.
by move=> i c; exact/commr_int.
Qed.

End NCRing.

(* Left semimodule over a commutative semiring *)
Module CSemiModule.
Section CSemiModule.
Context (C : Type) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (addC mulC : C -> C -> C).
Context (R : pzSemiRingType) (U : lSemiModType R) (CtoR : C -> R).
Context (vmR : positive -> R) (vmU : positive -> U).
Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).
Context (comm_vmR : forall x i, GRing.comm x (vmR i)).

(* Commutative polynomials *)
Notation Pol := (CPol.t C).
Notation eqbP := (@CPol.eqbP C eqbC).
Notation zeroP := (@CPol.zeroP C zeroC).
Notation oneP := (@CPol.oneP C oneC).
Notation addP := (@CPol.addP C eqbC zeroC addC).
Notation mulP := (@CPol.mulP C eqbC zeroC oneC addC mulC).
Notation evalP := (@CPol.evalP C R CtoR vmR +%R *%R (@GRing.exp R) 1).

Let evalDP := CPol.evalDP vmR eqbCsound CtoR_0 CtoR_D 1.
Let evalMP := CPol.evalMP eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M comm_vmR 1.
Let congr_evalP := CPol.congr_eval vmR eqbCsound 1.

(* Free semimodule *)
Notation Mod := (Mod.t Pol).
Notation eqbM := (@Mod.eqbM Pol eqbP).
Notation zeroM := (@Mod.MO Pol).
Notation mkXi := (@Mod.mkXi Pol oneP).
Notation addM := (@Mod.addM Pol eqbP zeroP addP).
Notation scaleM := (@Mod.scaleM Pol eqbP zeroP mulP).
Notation evalM := (@Mod.evalM Pol R U evalP vmU).

Implicit Types (P Q : Pol) (M : Mod).

Definition norm :=
  @ModuleSyntax.eval (RingSyntax.t C) Mod zeroM addM (fun => zeroM)
    (fun e => scaleM (@CSemiRing.norm C eqbC zeroC oneC addC mulC e)) mkXi.

Definition eval_aux s :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 +%R (fun=> 0)
    (fun c v => @CSemiRing.eval C R CtoR vmR c *: v)
    (fun i => vmU (Pos.pred (Pos.add i s))).

Lemma eval_norm_aux s e : evalM s (norm e) = eval_aux s e.
Proof.
elim: e s => //= [e1 IHe1 e2 IHe2|e1 e2 IHe2|i] s.
- by rewrite -IHe1 -IHe2 Mod.evalDM.
- by rewrite -IHe2 Mod.eval_scaleM// CSemiRing.eval_norm.
by rewrite CPol.eval1P// scale1r addr0.
Qed.

Definition eval :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 +%R (fun=> 0)
    (fun c v => @CSemiRing.eval C R CtoR vmR c *: v) vmU.

Lemma eval_norm e : evalM 1 (norm e) = eval e.
Proof.
rewrite eval_norm_aux; elim: e => /= [|? -> ? ->||? ? ->|i]//=.
by rewrite Pos.add_1_r Pos.pred_succ.
Qed.

Lemma sound lhs rhs : eqbM (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof.
by rewrite -!eval_norm; apply/(Mod.congr_eval vmU) => c c' /congr_evalP.
Qed.

End CSemiModule.

Lemma soundN (R : comPzSemiRingType) (U : lSemiModType R)
  (vmR : positive -> R) (vmU : positive -> U)
  (lhs rhs : ModuleSyntax.t (RingSyntax.t N)) :
  Mod.eqbM (CPol.eqbP N.eqb) (norm N.eqb N0 N.one N.add N.mul lhs)
    (norm N.eqb N0 N.one N.add N.mul rhs) ->
  eval (fun n => (N.to_nat n)%:R) vmR vmU lhs =
    eval (fun n => (N.to_nat n)%:R) vmR vmU rhs.
Proof.
apply: sound => //.
- by move=> n m /N.eqb_eq ->.
- by move=> ? ?; rewrite 2!rmorphD.
- by move=> ? ?; rewrite 2!rmorphM.
by move=> ? ?; apply: mulrC.
Qed.

End CSemiModule.

(* Left module over a commutative ring *)
Module CModule.
Section CModule.
Context (C : Type) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (oppC : C -> C) (addC mulC : C -> C -> C).
Context (R : pzRingType) (U : lmodType R) (CtoR : C -> R).
Context (vmR : positive -> R) (vmU : positive -> U).
Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_N : {morph CtoR : x / oppC x >-> - x}).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).
Context (comm_vmR : forall x i, GRing.comm x (vmR i)).

(* Commutative polynomials *)
Notation Pol := (CPol.t C).
Notation eqbP := (@CPol.eqbP C eqbC).
Notation zeroP := (@CPol.zeroP C zeroC).
Notation oneP := (@CPol.oneP C oneC).
Notation oppP := (@CPol.oppP C oppC).
Notation addP := (@CPol.addP C eqbC zeroC addC).
Notation mulP := (@CPol.mulP C eqbC zeroC oneC addC mulC).
Notation evalP := (@CPol.evalP C R CtoR vmR +%R *%R (@GRing.exp R) 1).

Let evalNP := CPol.evalNP vmR CtoR_N 1.
Let evalDP := CPol.evalDP vmR eqbCsound CtoR_0 CtoR_D 1.
Let evalMP := CPol.evalMP eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M comm_vmR 1.
Let congr_evalP := CPol.congr_eval vmR eqbCsound 1.

(* Free module *)
Notation Mod := (Mod.t Pol).
Notation eqbM := (@Mod.eqbM Pol eqbP).
Notation zeroM := (@Mod.MO Pol).
Notation mkXi := (@Mod.mkXi Pol oneP).
Notation oppM := (@Mod.oppM Pol oppP).
Notation addM := (@Mod.addM Pol eqbP zeroP addP).
Notation scaleM := (@Mod.scaleM Pol eqbP zeroP mulP).
Notation evalM := (@Mod.evalM Pol R U evalP vmU).

Implicit Types (P Q : Pol) (M : Mod).

Definition norm :=
  @ModuleSyntax.eval (RingSyntax.t C) Mod zeroM addM oppM
    (fun e => scaleM (@CRing.norm C eqbC zeroC oneC oppC addC mulC e)) mkXi.

Definition eval_aux s :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 +%R -%R
    (fun c v => @CRing.eval C R CtoR vmR c *: v)
    (fun i => vmU (Pos.pred (Pos.add i s))).

Lemma eval_norm_aux s e : evalM s (norm e) = eval_aux s e.
Proof.
elim: e s => //= [e1 IHe1 e2 IHe2|e1 IHe1|e1 e2 IHe2|i] s.
- by rewrite -IHe1 -IHe2 Mod.evalDM.
- by rewrite -IHe1 Mod.evalNM.
- by rewrite -IHe2 Mod.eval_scaleM// CRing.eval_norm.
by rewrite CPol.eval1P// scale1r addr0.
Qed.

Definition eval :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 +%R -%R
    (fun c v => @CRing.eval C R CtoR vmR c *: v) vmU.

Lemma eval_norm e : evalM 1 (norm e) = eval e.
Proof.
rewrite eval_norm_aux; elim: e => /= [|? -> ? ->|? ->|? ? ->|i]//=.
by rewrite Pos.add_1_r Pos.pred_succ.
Qed.

Lemma sound lhs rhs : eqbM (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof.
by rewrite -!eval_norm; apply/(Mod.congr_eval vmU) => c c' /congr_evalP.
Qed.

End CModule.

Lemma soundZ (R : comPzRingType) (U : lmodType R)
  (vmR : positive -> R) (vmU : positive -> U)
  (lhs rhs : ModuleSyntax.t (RingSyntax.t Z)) :
  Mod.eqbM (CPol.eqbP Z.eqb) (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul lhs)
    (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul rhs) ->
  eval (fun n => (int_of_Z n)%:~R) vmR vmU lhs =
    eval (fun n => (int_of_Z n)%:~R) vmR vmU rhs.
Proof.
apply: sound => //.
- by move=> n m /Z.eqb_eq->.
- by move=> ?; rewrite 2!rmorphN.
- by move=> ? ?; rewrite 2!rmorphD.
- by move=> ? ?; rewrite 2!rmorphM.
by move=> ? ?; apply: mulrC.
Qed.

End CModule.

(* Left semimodule over a non-commutative semiring *)
Module NCSemiModule.
Section NCSemiModule.
Context (C : Type) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (addC mulC : C -> C -> C).
Context (R : pzSemiRingType) (U : lSemiModType R) (CtoR : C -> R).
Context (vmR : positive -> R) (vmU : positive -> U).
Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).
Context (comm_vm_CtoR : forall i c, GRing.comm (vmR i) (CtoR c)).

(* Non-commutative polynomials *)
Notation Pol := (NCPol.t C).
Notation eqbP := (@NCPol.eqbP C eqbC).
Notation zeroP := (@NCPol.zeroP C zeroC).
Notation oneP := (@NCPol.oneP C oneC).
Notation addP := (@NCPol.addP C eqbC zeroC addC).
Notation mulP := (@NCPol.mulP C eqbC zeroC oneC addC mulC).
Notation evalP := (@NCPol.evalP C R CtoR vmR).

Let evalDP := NCPol.evalDP vmR eqbCsound CtoR_0 CtoR_D.
Let evalMP := NCPol.evalMP eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M comm_vm_CtoR.
Let congr_evalP := NCPol.congr_eval vmR eqbCsound.

(* Free semimodule *)
Notation Mod := (Mod.t Pol).
Notation eqbM := (@Mod.eqbM Pol eqbP).
Notation zeroM := (@Mod.MO Pol).
Notation mkXi := (@Mod.mkXi Pol oneP).
Notation addM := (@Mod.addM Pol eqbP zeroP addP).
Notation scaleM := (@Mod.scaleM Pol eqbP zeroP mulP).
Notation evalM := (@Mod.evalM Pol R U evalP vmU).

Implicit Types (P Q : Pol) (M : Mod).

Definition norm :=
  @ModuleSyntax.eval (RingSyntax.t C) Mod zeroM addM (fun => zeroM)
    (fun e => scaleM (@NCSemiRing.norm C eqbC zeroC oneC addC mulC e)) mkXi.

Definition eval_aux s :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 +%R (fun=> 0)
    (fun c v => @NCSemiRing.eval C R CtoR vmR c *: v)
    (fun i => vmU (Pos.pred (Pos.add i s))).

Lemma eval_norm_aux s e : evalM s (norm e) = eval_aux s e.
Proof.
elim: e s => //= [e1 IHe1 e2 IHe2|e1 e2 IHe2|i] s.
- by rewrite -IHe1 -IHe2 Mod.evalDM.
- by rewrite -IHe2 Mod.eval_scaleM// NCSemiRing.eval_norm.
by rewrite NCPol.eval1P// scale1r addr0.
Qed.

Definition eval :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 +%R (fun=> 0)
    (fun c v => @NCSemiRing.eval C R CtoR vmR c *: v) vmU.

Lemma eval_norm e : evalM 1 (norm e) = eval e.
Proof.
rewrite eval_norm_aux; elim: e => /= [|? -> ? ->||? ? ->|i]//=.
by rewrite Pos.add_1_r Pos.pred_succ.
Qed.

Lemma sound lhs rhs : eqbM (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof.
by rewrite -!eval_norm; apply/(Mod.congr_eval vmU) => c c' /congr_evalP.
Qed.

End NCSemiModule.

Lemma soundN (R : pzSemiRingType) (U : lSemiModType R)
  (vmR : positive -> R) (vmU : positive -> U)
  (lhs rhs : ModuleSyntax.t (RingSyntax.t N)) :
  Mod.eqbM (NCPol.eqbP N.eqb) (norm N.eqb N0 N.one N.add N.mul lhs)
    (norm N.eqb N0 N.one N.add N.mul rhs) ->
  eval (fun n => (N.to_nat n)%:R) vmR vmU lhs =
    eval (fun n => (N.to_nat n)%:R) vmR vmU rhs.
Proof.
apply: sound => //.
- by move=> n m /N.eqb_eq ->.
- by move=> ? ?; rewrite 2!rmorphD.
- by move=> ? ?; rewrite 2!rmorphM.
by move=> ? ?; exact: commr_nat.
Qed.

End NCSemiModule.

(* Left module over a non-commutative ring *)
Module NCModule.
Section NCModule.
Context (C : Type) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (oppC : C -> C) (addC mulC : C -> C -> C).
Context (R : pzRingType) (U : lmodType R) (CtoR : C -> R).
Context (vmR : positive -> R) (vmU : positive -> U).
Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_N : {morph CtoR : x / oppC x >-> - x}).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).
Context (comm_vm_CtoR : forall i c, GRing.comm (vmR i) (CtoR c)).

(* Non-commutative polynomials *)
Notation Pol := (NCPol.t C).
Notation eqbP := (@NCPol.eqbP C eqbC).
Notation zeroP := (@NCPol.zeroP C zeroC).
Notation oneP := (@NCPol.oneP C oneC).
Notation oppP := (@NCPol.oppP C oppC).
Notation addP := (@NCPol.addP C eqbC zeroC addC).
Notation mulP := (@NCPol.mulP C eqbC zeroC oneC addC mulC).
Notation evalP := (@NCPol.evalP C R CtoR vmR).

Let evalNP := NCPol.evalNP vmR CtoR_N.
Let evalDP := NCPol.evalDP vmR eqbCsound CtoR_0 CtoR_D.
Let evalMP := NCPol.evalMP eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M comm_vm_CtoR.
Let congr_evalP := NCPol.congr_eval vmR eqbCsound.

(* Free module *)
Notation Mod := (Mod.t Pol).
Notation eqbM := (@Mod.eqbM Pol eqbP).
Notation zeroM := (@Mod.MO Pol).
Notation mkXi := (@Mod.mkXi Pol oneP).
Notation oppM := (@Mod.oppM Pol oppP).
Notation addM := (@Mod.addM Pol eqbP zeroP addP).
Notation scaleM := (@Mod.scaleM Pol eqbP zeroP mulP).
Notation evalM := (@Mod.evalM Pol R U evalP vmU).

Implicit Types (P Q : Pol) (M : Mod).

Definition norm :=
  @ModuleSyntax.eval (RingSyntax.t C) Mod zeroM addM oppM
    (fun e => scaleM (@NCRing.norm C eqbC zeroC oneC oppC addC mulC e)) mkXi.

Definition eval_aux s :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 +%R -%R
    (fun c v => @NCRing.eval C R CtoR vmR c *: v)
    (fun i => vmU (Pos.pred (Pos.add i s))).

Lemma eval_norm_aux s e : evalM s (norm e) = eval_aux s e.
Proof.
elim: e s => //= [e1 IHe1 e2 IHe2|e1 IHe1|e1 e2 IHe2|i] s.
- by rewrite -IHe1 -IHe2 Mod.evalDM.
- by rewrite -IHe1 Mod.evalNM.
- by rewrite -IHe2 Mod.eval_scaleM// NCRing.eval_norm.
by rewrite NCPol.eval1P// scale1r addr0.
Qed.

Definition eval :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 +%R -%R
    (fun c v => @NCRing.eval C R CtoR vmR c *: v) vmU.

Lemma eval_norm e : evalM 1 (norm e) = eval e.
Proof.
rewrite eval_norm_aux; elim: e => /= [|? -> ? ->|? ->|? ? ->|i]//=.
by rewrite Pos.add_1_r Pos.pred_succ.
Qed.

Lemma sound lhs rhs : eqbM (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof.
by rewrite -!eval_norm; apply/(Mod.congr_eval vmU) => c c' /congr_evalP.
Qed.

End NCModule.

Lemma soundZ (R : pzRingType) (U : lmodType R)
  (vmR : positive -> R) (vmU : positive -> U)
  (lhs rhs : ModuleSyntax.t (RingSyntax.t Z)) :
  Mod.eqbM (NCPol.eqbP Z.eqb) (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul lhs)
    (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul rhs) ->
  eval (fun n => (int_of_Z n)%:~R) vmR vmU lhs =
    eval (fun n => (int_of_Z n)%:~R) vmR vmU rhs.
Proof.
apply: sound => //.
- by move=> n m /Z.eqb_eq->.
- by move=> ?; rewrite 2!rmorphN.
- by move=> ? ?; rewrite 2!rmorphD.
- by move=> ? ?; rewrite 2!rmorphM.
by move=> ? ?; exact: commr_int.
Qed.

End NCModule.

(* Non-commutative two-sided semialgebra *)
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
Notation zeroCP := (@CPol.zeroP C zeroC).
Notation oneCP := (@CPol.oneP C oneC).
Notation addCP := (@CPol.addP C eqbC zeroC addC).
Notation mulCP := (@CPol.mulP C eqbC zeroC oneC addC mulC).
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

Lemma eval_norm e : evalNP (norm e) = eval e.
Proof.
elim: e => //=.
- by rewrite NCPol.eval0P// CPol.eval0P// scale0r.
- by rewrite NCPol.eval1P// CPol.eval1P// scale1r.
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
- by move=> ? <- ?; rewrite evalXPN.
move=> ?.
by rewrite NCPol.eval_mkXi// (CPol.eval0P, CPol.eval1P)// (scale0r, scale1r).
Qed.

Lemma sound lhs rhs : eqbNP (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof.
rewrite -!eval_norm => /(NCPol.congr_eval vmA); apply.
by move=> c c' /(CPol.congr_eval vmR eqbCsound) ->.
Qed.

End SemiAlgebra.

Lemma soundN (R : pzSemiRingType) (A : pzSemiAlgType R)
  (vmR : positive -> R) (vmA : positive -> A)
  (lhs rhs : AlgebraSyntax.t (RingSyntax.t N)) :
  NCPol.eqbP (CPol.eqbP N.eqb) (norm N.eqb N0 N.one N.add N.mul lhs)
    (norm N.eqb N0 N.one N.add N.mul rhs) ->
  eval (fun n => (N.to_nat n)%:R) vmR vmA lhs =
    eval (fun n => (N.to_nat n)%:R) vmR vmA rhs.
Proof.
apply: sound => //.
- by move=> n m /N.eqb_eq ->.
- by move=> ? ?; rewrite 2!rmorphD.
by move=> ? ?; rewrite 2!rmorphM.
Qed.

End SemiAlgebra.

(* Non-commutative two-sided algebra *)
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
Notation zeroCP := (@CPol.zeroP C zeroC).
Notation oneCP := (@CPol.oneP C oneC).
Notation oppCP := (@CPol.oppP C oppC).
Notation addCP := (@CPol.addP C eqbC zeroC addC).
Notation mulCP := (@CPol.mulP C eqbC zeroC oneC addC mulC).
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
    (fun e => mulCNP (@CRing.norm C eqbC zeroC oneC oppC addC mulC e))
    powNPN mkNXi.

Definition eval :=
  @AlgebraSyntax.eval (RingSyntax.t C) A
    0 1 +%R *%R -%R (fun c a => @CRing.eval C R CtoR vmR c *: a)
    (fun x n => x ^+ N.to_nat n) vmA.

Lemma eval_norm e : evalNP (norm e) = eval e.
Proof.
elim: e => //=.
- by rewrite NCPol.eval0P// CPol.eval0P// scale0r.
- by rewrite NCPol.eval1P// CPol.eval1P// scale1r.
- by move=> ? <- ? <-; rewrite SemiAlgebra.evalDP.
- by move=> ? <- ? <-; rewrite SemiAlgebra.evalMP.
- by move=> ? <-; rewrite NCPol.evalNP// => ?; rewrite CPol.evalNP// scaleNr.
- move=> e ? <-; rewrite SemiAlgebra.evalMCP// -mulr_algl.
  rewrite SemiAlgebra.evalCPE CRing.eval_norm//.
  + by move=> ? ? /eqbCsound->.
  + by rewrite CtoR_0 scale0r.
  + by rewrite CtoR_1 scale1r.
  + by move=> ?; rewrite CtoR_N scaleNr.
  + by move=> ? ?; rewrite CtoR_D scalerDl.
  + by move=> ? ?; rewrite CtoR_M -scalerA mulr_algl.
  + by move=> ? ?; rewrite /GRing.comm -scalerAl -scalerAr mul1r mulr1.
  rewrite -[RHS]mulr_algl; congr *%R.
  elim: e => //=[||? -> ? ->|? -> ? ->|? ->|? -> ?].
  + by rewrite scale0r.
  + by rewrite scale1r.
  + by rewrite scalerDl.
  + by rewrite -[RHS]in_algE rmorphM.
  + by rewrite scaleNr.
  by rewrite -[RHS]in_algE rmorphXn.
- by move=> ? <- ?; rewrite SemiAlgebra.evalXPN.
move=> ?.
by rewrite NCPol.eval_mkXi// (CPol.eval0P, CPol.eval1P)// (scale0r, scale1r).
Qed.

Lemma sound lhs rhs : eqbNP (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof.
rewrite -!eval_norm => /(NCPol.congr_eval vmA); apply.
by move=> c c' /(CPol.congr_eval vmR eqbCsound) ->.
Qed.

End Algebra.

Lemma soundZ (R : pzRingType) (A : pzAlgType R)
  (vmR : positive -> R) (vmA : positive -> A)
  (lhs rhs : AlgebraSyntax.t (RingSyntax.t Z)) :
  NCPol.eqbP (CPol.eqbP Z.eqb) (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul lhs)
    (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul rhs) ->
  eval (fun n => (int_of_Z n)%:~R) vmR vmA lhs =
    eval (fun n => (int_of_Z n)%:~R) vmR vmA rhs.
Proof.
apply: sound => //.
- by move=> n m /Z.eqb_eq ->.
- by move=> ?; rewrite 2!rmorphN.
- by move=> ? ?; rewrite 2!rmorphD.
by move=> ? ?; rewrite 2!rmorphM.
Qed.

End Algebra.

Module Import Internal.

Ltac ring_reflection Lem R VM LHS RHS :=
  exact (Lem R (@VarMap.find R 0%R VM) LHS RHS ltac:(vm_compute; reflexivity)).
Ltac module_reflection Lem R U VMR VMU LHS RHS :=
  exact (Lem R U (@VarMap.find R 0%R VMR) (@VarMap.find U 0%R VMU)
             LHS RHS ltac:(vm_compute; reflexivity)).
Ltac algebra_reflection Lem R A VMR VMA LHS RHS :=
  exact (Lem R A (@VarMap.find R 0%R VMR) (@VarMap.find A 0%R VMA)
             LHS RHS ltac:(vm_compute; reflexivity)).

End Internal.

Elpi Tactic ring.
Elpi Accumulate lp:{{

func ground-nat term ->.
ground-nat {{ O }} :- !.
ground-nat {{ S lp:In }} :- !, ground-nat In.

func ground-int term ->.
ground-int {{ Posz lp:In }} :- !, ground-nat In.
ground-int {{ Negz lp:In }} :- !, ground-nat In.

func int->positive int -> term.
int->positive 1 {{ lib:num.pos.xH }} :- !.
int->positive N {{ lib:num.pos.xO lp:T }} :-
  0 is N mod 2, !, int->positive { calc (N div 2) } T.
int->positive N {{ lib:num.pos.xI lp:T }} :-
  1 is N mod 2, !, int->positive { calc (N div 2) } T.

pred coq.ltac.call-with-error
  i:string, i:list argument, i:string, i:goal, o:list sealed-goal.
coq.ltac.call-with-error Tac Args _ G GS :- coq.ltac.call Tac Args G GS.
coq.ltac.call-with-error _ _ Err _ _ :- coq.ltac.fail 0 Err.

namespace varmap {

pred mem o:list term, o:term, o:int.
mem [X|_] X 0 :- !.
mem [Y|_] X 0 :- Y = app [H|_], X = app [H|_], coq.unify-eq X Y ok, !.
mem [_|XS] X M :- !, mem XS X N, M is N + 1.

pred close o:list term.
close [] :- !.
close [_|XS] :- close XS.

func halve list term -> list term, list term.
halve [] [] [] :- !.
halve [X] [X] [] :- !.
halve [X, Y|XS] [X|Left] [Y|Right] :- !, halve XS Left Right.

func list->vm term, list term -> term.
list->vm T [] {{ @VarMap.Nil lp:T }}.
list->vm T [X|XS] {{ @VarMap.Branch lp:T lp:X lp:Left' lp:Right' }} :- !,
  halve XS Left Right, !,
  list->vm T Left Left', !,
  list->vm T Right Right'.

}

% Succeeds if the carrier only has a "semi" structure
pred flag.semi.

%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Semirings and rings
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
namespace ring {

% The predicates for configuring the reification procedure

pred baseaddmagma -> term.    % baseAddMagmaType: add
pred baseaddumagma -> term.   % baseAddUMagmaType: zero, natmul
pred basezmodule -> term.     % baseZmodType: opp
pred zmodule -> term.         % zmodType: intmul
pred semiring -> term.        % pzSemiRingType: one, mul, exp

pred build.zero -> term.
pred build.one -> term.
pred build.add term, term -> term.
pred build.mul term, term -> term.
pred build.opp term -> term.
pred build.pow term, term -> term.
pred build.N-constant term -> term.
pred build.Z-constant term -> term.
pred build.variable term -> term.

% The reification procedure
pred quote term -> term, list term.
quote {{ @GRing.zero lp:R }} Out _ :-
  coq.unify-eq R { baseaddumagma } ok, !,
  build.zero Out.
quote {{ @GRing.one lp:R }} Out _ :-
  coq.unify-eq R { semiring } ok, !,
  build.one Out.
quote {{ @GRing.add lp:R lp:In1 lp:In2 }} Out VM :-
  coq.unify-eq R { baseaddmagma } ok, !,
  quote In1 Out1 VM,
  quote In2 Out2 VM,
  build.add Out1 Out2 Out.
quote {{ @GRing.mul lp:R lp:In1 lp:In2 }} Out VM :-
  coq.unify-eq R { semiring } ok, !,
  quote In1 Out1 VM,
  quote In2 Out2 VM,
  build.mul Out1 Out2 Out.
quote {{ @GRing.opp lp:R lp:In1 }} Out VM :-
  coq.unify-eq R { basezmodule } ok, !,
  quote In1 Out1 VM,
  build.opp Out1 Out.
quote {{ @GRing.exp lp:R lp:In1 lp:In2 }} Out VM :-
  coq.unify-eq R { semiring } ok,
  ground-nat In2, !,
  quote In1 Out1 VM,
  coq.reduction.vm.norm {{ N.of_nat lp:In2 }} {{ N }} Out2,
  build.pow Out1 Out2 Out.
quote {{ @GRing.natmul lp:R1 (@GRing.one lp:R2) lp:In1 }} Out _ :-
  flag.semi,
  coq.unify-eq R1 { baseaddumagma } ok,
  coq.unify-eq R2 { semiring } ok, !,
  coq.reduction.vm.norm {{ N.of_nat lp:In1 }} {{ N }} Out1,
  build.N-constant Out1 Out.
quote {{ @intmul lp:R1 (@GRing.one lp:R2) lp:In1 }} Out _ :-
  not flag.semi,
  coq.unify-eq R1 { zmodule } ok,
  coq.unify-eq R2 { semiring } ok, !,
  coq.reduction.vm.norm {{ Z_of_int lp:In1 }} {{ Z }} Out1,
  build.Z-constant Out1 Out.
quote In Out VM :-
  varmap.mem VM In N, !,
  build.variable { int->positive {calc (N + 1)} } Out.

pred solve term, term, term, goal -> list sealed-goal.
% rings
solve Ty LHS RHS G SubGL :-
  coq.unify-eq Ty {{ @GRing.PzRing.sort lp:Ring }} ok,
  coq.unify-eq Ty {{ @GRing.PzSemiRing.sort lp:SemiRing }} ok,
  coq.unify-eq Ty {{ @Algebra.Zmodule.sort lp:Zmodule }} ok,
  coq.unify-eq Ty {{ @GRing.BaseZmodule.sort lp:BaseZmodule }} ok,
  coq.unify-eq Ty {{ @GRing.BaseAddUMagma.sort lp:BaseAddUMagma }} ok,
  coq.unify-eq Ty {{ @GRing.BaseAddMagma.sort lp:BaseAddMagma }} ok, !,
  Env = [
      (flag.semi :- !, fail),
      (semiring SemiRing :- !),
      (zmodule Zmodule :- !),
      (basezmodule BaseZmodule :- !),
      (baseaddumagma BaseAddUMagma :- !),
      (baseaddmagma BaseAddMagma :- !),
      (build.zero {{ @RingSyntax.Zero Z }} :- !),
      (build.one {{ @RingSyntax.One Z }} :- !),
      (pi In1 In2\
         build.add In1 In2 {{ @RingSyntax.Add Z lp:In1 lp:In2 }} :- !),
      (pi In1 In2\
         build.mul In1 In2 {{ @RingSyntax.Mul Z lp:In1 lp:In2 }} :- !),
      (pi In\ build.opp In {{ @RingSyntax.Opp Z lp:In }} :- !),
      (pi In1 In2\
         build.pow In1 In2 {{ @RingSyntax.Pow Z lp:In1 lp:In2 }} :- !),
      (pi In Out\ build.N-constant In Out :- !, fail),
      (pi In\ build.Z-constant In {{ @RingSyntax.Const Z lp:In }} :- !),
      (pi In\ build.variable In {{ @RingSyntax.Var Z lp:In }} :- !)], !,
  (Env => quote LHS OutLHS VM), !,
  (Env => quote RHS OutRHS VM), !,
  varmap.close VM,
  varmap.list->vm Ty VM VM',
  if (coq.unify-eq Ty {{ GRing.ComPzRing.sort lp:ComRing }} ok)
       (coq.ltac.call-with-error "ring_reflection"
          [trm {{ @CRing.soundZ }}, trm ComRing,
            trm VM', trm OutLHS, trm OutRHS]
          "Not a valid commutative ring equation" G SubGL)
       (coq.ltac.call-with-error "ring_reflection"
          [trm {{ @NCRing.soundZ }}, trm Ring, trm VM', trm OutLHS, trm OutRHS]
          "Not a valid non-commutative ring equation" G SubGL).
% semirings
solve Ty LHS RHS G SubGL :-
  coq.unify-eq Ty {{ @GRing.PzSemiRing.sort lp:SemiRing }} ok,
  coq.unify-eq Ty {{ @GRing.BaseAddUMagma.sort lp:BaseAddUMagma }} ok,
  coq.unify-eq Ty {{ @GRing.BaseAddMagma.sort lp:BaseAddMagma }} ok, !,
  Env = [
      (flag.semi :- !),
      (semiring SemiRing :- !),
      (pi In\ zmodule In :- !, fail),
      (pi In\ basezmodule In :- !, fail),
      (baseaddumagma BaseAddUMagma :- !),
      (baseaddmagma BaseAddMagma :- !),
      (build.zero {{ @RingSyntax.Zero N }} :- !),
      (build.one {{ @RingSyntax.One N }} :- !),
      (pi In1 In2\
         build.add In1 In2 {{ @RingSyntax.Add N lp:In1 lp:In2 }} :- !),
      (pi In1 In2\
         build.mul In1 In2 {{ @RingSyntax.Mul N lp:In1 lp:In2 }} :- !),
      (pi In Out\ build.opp In Out :- !, fail),
      (pi In1 In2\
         build.pow In1 In2 {{ @RingSyntax.Pow N lp:In1 lp:In2 }} :- !),
      (pi In\ build.N-constant In {{ @RingSyntax.Const N lp:In }} :- !),
      (pi In\ build.variable In {{ @RingSyntax.Var N lp:In }} :- !)], !,
  (Env => quote LHS OutLHS VM), !,
  (Env => quote RHS OutRHS VM), !,
  varmap.close VM,
  varmap.list->vm Ty VM VM',
  if (coq.unify-eq Ty {{ GRing.ComPzSemiRing.sort lp:ComSemiRing }} ok)
       (coq.ltac.call-with-error "ring_reflection"
          [trm {{ @CSemiRing.soundN }}, trm ComSemiRing, trm VM',
            trm OutLHS, trm OutRHS]
          "Not a valid commutative semiring equation" G SubGL)
       (coq.ltac.call-with-error "ring_reflection"
          [trm {{ @NCSemiRing.soundN }}, trm SemiRing, trm VM',
            trm OutLHS, trm OutRHS]
          "Not a valid non-commutative semiring equation" G SubGL).

}

%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% (Semi)modules and (Semi)algebras
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
namespace modalg {

% The predicates for configuring the reification procedure

pred baseaddmagma -> term.    % baseAddMagmaType: add
pred baseaddumagma -> term.   % baseAddUMagmaType: zero
pred basezmodule -> term.     % baseZmodType: opp
pred semiring -> term.        % pzSemiRingType: one, mul, exp
pred lsemimodule -> term.     % lsemiModType: scale
pred semialgebra -> term.     % pzSemiAlgType

pred build.zero -> term.
pred build.one -> term.
pred build.add term, term -> term.
pred build.mul term, term -> term.
pred build.opp term -> term.
pred build.scale term, term -> term.
pred build.pow term, term -> term.
pred build.variable term -> term.

% The reification procedure
pred quote term -> term, list term, list term.
quote {{ @GRing.zero lp:A }} Out _ _ :-
  coq.unify-eq A { baseaddumagma } ok, !,
  build.zero Out.
quote {{ @GRing.one lp:A }} Out _ _ :-
  coq.unify-eq A { semiring } ok, !,
  build.one Out.
quote {{ @GRing.add lp:A lp:In1 lp:In2 }} Out VMR VMM :-
  coq.unify-eq A { baseaddmagma } ok, !,
  quote In1 Out1 VMR VMM,
  quote In2 Out2 VMR VMM,
  build.add Out1 Out2 Out.
quote {{ @GRing.mul lp:A lp:In1 lp:In2 }} Out VMR VMM :-
  coq.unify-eq A { semiring } ok, !,
  quote In1 Out1 VMR VMM,
  quote In2 Out2 VMR VMM,
  build.mul Out1 Out2 Out.
quote {{ @GRing.opp lp:A lp:In1 }} Out VMR VMM :-
  coq.unify-eq A { basezmodule } ok, !,
  quote In1 Out1 VMR VMM,
  build.opp Out1 Out.
quote {{ @GRing.scale _ lp:A lp:In1 lp:In2 }} Out VMR VMM :-
  coq.unify-eq A { lsemimodule } ok, !,
  ring.quote In1 Out1 VMR,
  quote In2 Out2 VMR VMM,
  build.scale Out1 Out2 Out.
quote {{ @GRing.exp lp:A lp:In1 lp:In2 }} Out VMR VMM :-
  coq.unify-eq A { semiring } ok,
  ground-nat In2, !,
  quote In1 Out1 VMR VMM,
  coq.reduction.vm.norm {{ N.of_nat lp:In2 }} {{ N }} Out2,
  build.pow Out1 Out2 Out.
quote In Out _ VMM :-
  varmap.mem VMM In N, !,
  build.variable { int->positive {calc (N + 1)} } Out.

pred solve term, term, term, goal -> list sealed-goal.
% algebras
solve Ty LHS RHS G SubGL :-
  coq.unify-eq Ty {{ @GRing.PzAlgebra.sort lp:ScRing lp:Algebra }} ok,
  coq.unify-eq Ty {{ @GRing.PzSemiAlgebra.sort lp:ScSemiRing lp:SemiAlgebra }} ok,
  coq.unify-eq Ty {{ @GRing.LSemiModule.sort _ lp:LSemiModule }} ok,
  coq.unify-eq Ty {{ @GRing.PzSemiRing.sort lp:SemiRing }} ok,
  coq.unify-eq Ty {{ @GRing.BaseZmodule.sort lp:BaseZmodule }} ok,
  coq.unify-eq Ty {{ @GRing.BaseAddUMagma.sort lp:BaseAddUMagma }} ok,
  coq.unify-eq Ty {{ @GRing.BaseAddMagma.sort lp:BaseAddMagma }} ok,
  ScTy = {{ @GRing.PzRing.sort lp:ScRing }},
  coq.unify-eq ScTy {{ @Algebra.Zmodule.sort lp:ScZmodule }} ok,
  coq.unify-eq ScTy {{ @GRing.BaseZmodule.sort lp:ScBaseZmodule }} ok,
  coq.unify-eq ScTy {{ @GRing.BaseAddUMagma.sort lp:ScBaseAddUMagma }} ok,
  coq.unify-eq ScTy {{ @GRing.BaseAddMagma.sort lp:ScBaseAddMagma }} ok,
  !,
  Env = [
      (flag.semi :- !, fail),
      (semialgebra SemiAlgebra :- !),
      (lsemimodule LSemiModule :- !),
      (semiring SemiRing :- !),
      (basezmodule BaseZmodule :- !),
      (baseaddumagma BaseAddUMagma :- !),
      (baseaddmagma BaseAddMagma :- !),
      (ring.semiring ScSemiRing :- !),
      (ring.zmodule ScZmodule :- !),
      (ring.basezmodule ScBaseZmodule :- !),
      (ring.baseaddumagma ScBaseAddUMagma :- !),
      (ring.baseaddmagma ScBaseAddMagma :- !),
      (build.zero {{ @AlgebraSyntax.Zero (RingSyntax.t Z) }} :- !),
      (build.one {{ @AlgebraSyntax.One (RingSyntax.t Z) }} :- !),
      (pi In1 In2\
         build.add In1 In2 {{ @AlgebraSyntax.Add (RingSyntax.t Z) lp:In1 lp:In2 }} :- !),
      (pi In1 In2\
         build.mul In1 In2 {{ @AlgebraSyntax.Mul (RingSyntax.t Z) lp:In1 lp:In2 }} :- !),
      (pi In\ build.opp In {{ @AlgebraSyntax.Opp (RingSyntax.t Z) lp:In }} :- !),
      (pi In1 In2\
         build.scale In1 In2 {{ @AlgebraSyntax.Scale (RingSyntax.t Z) lp:In1 lp:In2 }} :- !),
      (pi In1 In2\
         build.pow In1 In2 {{ @AlgebraSyntax.Pow (RingSyntax.t Z) lp:In1 lp:In2 }} :- !),
      (pi In\ build.variable In {{ @AlgebraSyntax.Var (RingSyntax.t Z) lp:In }} :- !),
      (ring.build.zero {{ @RingSyntax.Zero Z }} :- !),
      (ring.build.one {{ @RingSyntax.One Z }} :- !),
      (pi In1 In2\
         ring.build.add In1 In2 {{ @RingSyntax.Add Z lp:In1 lp:In2 }} :- !),
      (pi In1 In2\
         ring.build.mul In1 In2 {{ @RingSyntax.Mul Z lp:In1 lp:In2 }} :- !),
      (pi In\ ring.build.opp In {{ @RingSyntax.Opp Z lp:In }} :- !),
      (pi In1 In2\
         ring.build.pow In1 In2 {{ @RingSyntax.Pow Z lp:In1 lp:In2 }} :- !),
      (pi In Out\ ring.build.N-constant In Out :- !, fail),
      (pi In\ ring.build.Z-constant In {{ @RingSyntax.Const Z lp:In }} :- !),
      (pi In\ ring.build.variable In {{ @RingSyntax.Var Z lp:In }} :- !)], !,
  (Env => quote LHS OutLHS VMR VMA), !,
  (Env => quote RHS OutRHS VMR VMA), !,
  varmap.close VMR,
  varmap.list->vm ScTy VMR VMR',
  varmap.close VMA,
  varmap.list->vm Ty VMA VMA',
  coq.ltac.call-with-error "algebra_reflection"
    [trm {{ @Algebra.soundZ }}, trm ScRing, trm Algebra,
      trm VMR', trm VMA', trm OutLHS, trm OutRHS]
    "Not a valid algebra equation" G SubGL.
% semialgebras
solve Ty LHS RHS G SubGL :-
  coq.unify-eq Ty {{ @GRing.PzSemiAlgebra.sort lp:ScSemiRing lp:SemiAlgebra }} ok,
  coq.unify-eq Ty {{ @GRing.LSemiModule.sort _ lp:LSemiModule }} ok,
  coq.unify-eq Ty {{ @GRing.PzSemiRing.sort lp:SemiRing }} ok,
  coq.unify-eq Ty {{ @GRing.BaseAddUMagma.sort lp:BaseAddUMagma }} ok,
  coq.unify-eq Ty {{ @GRing.BaseAddMagma.sort lp:BaseAddMagma }} ok,
  ScTy = {{ @GRing.PzSemiRing.sort lp:ScSemiRing }},
  coq.unify-eq ScTy {{ @GRing.BaseAddUMagma.sort lp:ScBaseAddUMagma }} ok,
  coq.unify-eq ScTy {{ @GRing.BaseAddMagma.sort lp:ScBaseAddMagma }} ok,
  !,
  Env = [
      (flag.semi :- !),
      (semialgebra SemiAlgebra :- !),
      (lsemimodule LSemiModule :- !),
      (semiring SemiRing :- !),
      (pi In\ basezmodule In :- !, fail),
      (baseaddumagma BaseAddUMagma :- !),
      (baseaddmagma BaseAddMagma :- !),
      (ring.semiring ScSemiRing :- !),
      (pi In\ ring.zmodule In :- !, fail),
      (pi In\ ring.basezmodule In :- !, fail),
      (ring.baseaddumagma ScBaseAddUMagma :- !),
      (ring.baseaddmagma ScBaseAddMagma :- !),
      (build.zero {{ @AlgebraSyntax.Zero (RingSyntax.t N) }} :- !),
      (build.one {{ @AlgebraSyntax.One (RingSyntax.t N) }} :- !),
      (pi In1 In2\
         build.add In1 In2 {{ @AlgebraSyntax.Add (RingSyntax.t N) lp:In1 lp:In2 }} :- !),
      (pi In1 In2\
         build.mul In1 In2 {{ @AlgebraSyntax.Mul (RingSyntax.t N) lp:In1 lp:In2 }} :- !),
      (pi In Out\ build.opp In Out :- !, fail),
      (pi In1 In2\
         build.scale In1 In2 {{ @AlgebraSyntax.Scale (RingSyntax.t N) lp:In1 lp:In2 }} :- !),
      (pi In1 In2\
         build.pow In1 In2 {{ @AlgebraSyntax.Pow (RingSyntax.t N) lp:In1 lp:In2 }} :- !),
      (pi In\ build.variable In {{ @AlgebraSyntax.Var (RingSyntax.t N) lp:In }} :- !),
      (ring.build.zero {{ @RingSyntax.Zero N }} :- !),
      (ring.build.one {{ @RingSyntax.One N }} :- !),
      (pi In1 In2\
         ring.build.add In1 In2 {{ @RingSyntax.Add N lp:In1 lp:In2 }} :- !),
      (pi In1 In2\
         ring.build.mul In1 In2 {{ @RingSyntax.Mul N lp:In1 lp:In2 }} :- !),
      (pi In Out\ ring.build.opp In Out :- !, fail),
      (pi In1 In2\
         ring.build.pow In1 In2 {{ @RingSyntax.Pow N lp:In1 lp:In2 }} :- !),
      (pi In\ ring.build.N-constant In {{ @RingSyntax.Const N lp:In }} :- !),
      (pi In Out\ ring.build.Z-constant In Out :- !, fail),
      (pi In\ ring.build.variable In {{ @RingSyntax.Var N lp:In }} :- !)], !,
  (Env => quote LHS OutLHS VMR VMA), !,
  (Env => quote RHS OutRHS VMR VMA), !,
  varmap.close VMR,
  varmap.list->vm ScTy VMR VMR',
  varmap.close VMA,
  varmap.list->vm Ty VMA VMA',
  coq.ltac.call-with-error "algebra_reflection"
    [trm {{ @SemiAlgebra.soundN }}, trm ScSemiRing, trm SemiAlgebra,
      trm VMR', trm VMA', trm OutLHS, trm OutRHS]
    "Not a valid semialgebra equation" G SubGL.
% modules
solve Ty LHS RHS G SubGL :-
  coq.unify-eq Ty {{ @GRing.Lmodule.sort lp:ScRing lp:LModule }} ok,
  coq.unify-eq Ty {{ @GRing.LSemiModule.sort lp:ScSemiRing lp:LSemiModule }} ok,
  coq.unify-eq Ty {{ @GRing.BaseZmodule.sort lp:BaseZmodule }} ok,
  coq.unify-eq Ty {{ @GRing.BaseAddUMagma.sort lp:BaseAddUMagma }} ok,
  coq.unify-eq Ty {{ @GRing.BaseAddMagma.sort lp:BaseAddMagma }} ok,
  ScTy = {{ @GRing.PzRing.sort lp:ScRing }},
  coq.unify-eq ScTy {{ @Algebra.Zmodule.sort lp:ScZmodule }} ok,
  coq.unify-eq ScTy {{ @GRing.BaseZmodule.sort lp:ScBaseZmodule }} ok,
  coq.unify-eq ScTy {{ @GRing.BaseAddUMagma.sort lp:ScBaseAddUMagma }} ok,
  coq.unify-eq ScTy {{ @GRing.BaseAddMagma.sort lp:ScBaseAddMagma }} ok,
  !,
  Env = [
      (flag.semi :- !, fail),
      (pi In\ semialgebra In :- !, fail),
      (lsemimodule LSemiModule :- !),
      (pi In\ semiring _ :- !, fail),
      (basezmodule BaseZmodule :- !),
      (baseaddumagma BaseAddUMagma :- !),
      (baseaddmagma BaseAddMagma :- !),
      (ring.semiring ScSemiRing :- !),
      (ring.zmodule ScZmodule :- !),
      (ring.basezmodule ScBaseZmodule :- !),
      (ring.baseaddumagma ScBaseAddUMagma :- !),
      (ring.baseaddmagma ScBaseAddMagma :- !),
      (build.zero {{ @ModuleSyntax.Zero (RingSyntax.t Z) }} :- !),
      (pi Out\ build.one Out :- !, fail),
      (pi In1 In2\
         build.add In1 In2 {{ @ModuleSyntax.Add (RingSyntax.t Z) lp:In1 lp:In2 }} :- !),
      (pi In1 In2 Out\ build.mul In1 In2 Out :- !),
      (pi In\ build.opp In {{ @ModuleSyntax.Opp (RingSyntax.t Z) lp:In }} :- !),
      (pi In1 In2\
         build.scale In1 In2 {{ @ModuleSyntax.Scale (RingSyntax.t Z) lp:In1 lp:In2 }} :- !),
      (pi In1 In2 Out\ build.pow In1 In2 Out :- !, fail),
      (pi In\ build.variable In {{ @ModuleSyntax.Var (RingSyntax.t Z) lp:In }} :- !),
      (ring.build.zero {{ @RingSyntax.Zero Z }} :- !),
      (ring.build.one {{ @RingSyntax.One Z }} :- !),
      (pi In1 In2\
         ring.build.add In1 In2 {{ @RingSyntax.Add Z lp:In1 lp:In2 }} :- !),
      (pi In1 In2\
         ring.build.mul In1 In2 {{ @RingSyntax.Mul Z lp:In1 lp:In2 }} :- !),
      (pi In\ ring.build.opp In {{ @RingSyntax.Opp Z lp:In }} :- !),
      (pi In1 In2\
         ring.build.pow In1 In2 {{ @RingSyntax.Pow Z lp:In1 lp:In2 }} :- !),
      (pi In Out\ ring.build.N-constant In Out :- !, fail),
      (pi In\ ring.build.Z-constant In {{ @RingSyntax.Const Z lp:In }} :- !),
      (pi In\ ring.build.variable In {{ @RingSyntax.Var Z lp:In }} :- !)], !,
  (Env => quote LHS OutLHS VMR VMM), !,
  (Env => quote RHS OutRHS VMR VMM), !,
  varmap.close VMR,
  varmap.list->vm ScTy VMR VMR',
  varmap.close VMM,
  varmap.list->vm Ty VMM VMM',
  if (coq.unify-eq ScTy {{ GRing.ComPzRing.sort lp:ScComRing }} ok)
       (coq.ltac.call-with-error "module_reflection"
          [trm {{ @CModule.soundZ }}, trm ScComRing, trm LModule,
            trm VMR', trm VMM', trm OutLHS, trm OutRHS]
          "Not a valid module equation" G SubGL)
       (coq.ltac.call-with-error "module_reflection"
          [trm {{ @NCModule.soundZ }}, trm ScRing, trm LModule,
            trm VMR', trm VMM', trm OutLHS, trm OutRHS]
          "Not a valid module equation" G SubGL).
% semimodules
solve Ty LHS RHS G SubGL :-
  coq.unify-eq Ty {{ @GRing.LSemiModule.sort _ lp:LSemiModule }} ok,
  coq.unify-eq Ty {{ @GRing.BaseAddUMagma.sort lp:BaseAddUMagma }} ok,
  coq.unify-eq Ty {{ @GRing.BaseAddMagma.sort lp:BaseAddMagma }} ok,
  ScTy = {{ @GRing.PzSemiRing.sort lp:ScSemiRing }},
  coq.unify-eq ScTy {{ @GRing.BaseAddUMagma.sort lp:ScBaseAddUMagma }} ok,
  coq.unify-eq ScTy {{ @GRing.BaseAddMagma.sort lp:ScBaseAddMagma }} ok,
  !,
  Env = [
      (flag.semi :- !),
      (pi In\ semialgebra In :- !, fail),
      (lsemimodule LSemiModule :- !),
      (pi In\ semiring In :- !, fail),
      (pi In\ basezmodule In :- !, fail),
      (baseaddumagma BaseAddUMagma :- !),
      (baseaddmagma BaseAddMagma :- !),
      (ring.semiring ScSemiRing :- !),
      (pi In\ ring.zmodule In :- !, fail),
      (pi In\ ring.basezmodule In :- !, fail),
      (ring.baseaddumagma ScBaseAddUMagma :- !),
      (ring.baseaddmagma ScBaseAddMagma :- !),
      (build.zero {{ @ModuleSyntax.Zero (RingSyntax.t N) }} :- !),
      (pi Out\ build.one Out :- !, fail),
      (pi In1 In2\
         build.add In1 In2 {{ @ModuleSyntax.Add (RingSyntax.t N) lp:In1 lp:In2 }} :- !),
      (pi In1 In2 Out\ build.mul In1 In2 Out :- !),
      (pi In Out\ build.opp In Out :- !, fail),
      (pi In1 In2\
         build.scale In1 In2 {{ @ModuleSyntax.Scale (RingSyntax.t N) lp:In1 lp:In2 }} :- !),
      (pi In1 In2 Out\ build.pow In1 In2 Out :- !, fail),
      (pi In\ build.variable In {{ @ModuleSyntax.Var (RingSyntax.t N) lp:In }} :- !),
      (ring.build.zero {{ @RingSyntax.Zero N }} :- !),
      (ring.build.one {{ @RingSyntax.One N }} :- !),
      (pi In1 In2\
         ring.build.add In1 In2 {{ @RingSyntax.Add N lp:In1 lp:In2 }} :- !),
      (pi In1 In2\
         ring.build.mul In1 In2 {{ @RingSyntax.Mul N lp:In1 lp:In2 }} :- !),
      (pi In Out\ ring.build.opp In Out :- !, fail),
      (pi In1 In2\
         ring.build.pow In1 In2 {{ @RingSyntax.Pow N lp:In1 lp:In2 }} :- !),
      (pi In\ ring.build.N-constant In {{ @RingSyntax.Const N lp:In }} :- !),
      (pi In Out\ ring.build.Z-constant In Out :- !, fail),
      (pi In\ ring.build.variable In {{ @RingSyntax.Var N lp:In }} :- !)], !,
  (Env => quote LHS OutLHS VMR VMM), !,
  (Env => quote RHS OutRHS VMR VMM), !,
  varmap.close VMR,
  varmap.list->vm ScTy VMR VMR',
  varmap.close VMM,
  varmap.list->vm Ty VMM VMM',
  if (coq.unify-eq ScTy {{ GRing.ComPzSemiRing.sort lp:ScComSemiRing }} ok)
       (coq.ltac.call-with-error "module_reflection"
          [trm {{ @CSemiModule.soundN }}, trm ScComSemiRing, trm LSemiModule,
            trm VMR', trm VMM', trm OutLHS, trm OutRHS]
          "Not a valid semimodule equation" G SubGL)
       (coq.ltac.call-with-error "module_reflection"
          [trm {{ @NCSemiModule.soundN }}, trm ScSemiRing, trm LModule,
            trm VMR', trm VMM', trm OutLHS, trm OutRHS]
          "Not a valid semimodule equation" G SubGL).

}

%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Entry point
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
solve (goal _ _ P _ _ as G) SubGL :-
  std.assert-ok! (coq.unify-eq P {{ @eq lp:Ty lp:LHS lp:RHS }})
    "The goal is not an equation",
  (modalg.solve Ty LHS RHS G SubGL;
   ring.solve Ty LHS RHS G SubGL).

}}.

(* Examples *)
Module Examples.

Goal forall (R : pzSemiRingType) (x : R), (x + 1) ^+ 2 = x ^+ 2 + x * 2 + 1.
Proof.
move=> R x.
by elpi ring.
Qed.

Goal forall (R : comPzSemiRingType) (x y : R),
    (x + y) * (x + y) = x ^+ 2 + y ^+ 2 + x * y * 2.
Proof.
move=> R x y.
by elpi ring.
Qed.

Goal forall (R : pzRingType) (x : R), (x + 1) * (x - 1) = x ^+ 2 - 1.
Proof.
move=> R x.
by elpi ring.
Qed.

Goal forall (R : comPzRingType) (x y : R), (x + y) * (x - y) = x ^+ 2 - y ^+ 2.
Proof.
move=> R x y.
by elpi ring.
Qed.

Goal forall (R : pzSemiRingType) (U : lSemiModType R) (x : R) (u v : U),
    (x + 1) *: (u + v) = x *: u + u + v + x *: v.
Proof.
move=> R U x u v.
by elpi ring.
Qed.

Goal forall (R : comPzSemiRingType) (U : lSemiModType R) (x y : R) (u : U),
    ((x + y) * (x + y)) *: u = x ^+ 2 *: u + y ^+ 2 *: u + 2 *: (x *: (y *: u)).
Proof.
move=> R U x y u.
by elpi ring.
Qed.

Goal forall (R : pzRingType) (U : lmodType R) (x : R) (u : U),
    ((x + 1) * (x - 1)) *: u = x ^+ 2 *: u - u.
Proof.
move=> R U x u.
by elpi ring.
Qed.

Goal forall (R : comPzRingType) (U : lmodType R) (x y : R) (u : U),
    ((x + y) * (x - y)) *: u = x ^+ 2 *: u - y ^+ 2 *: u.
Proof.
move=> R U x y u.
elpi ring.
Qed.

Goal forall (R : pzSemiRingType) (A : pzSemiAlgType R) (a b : R) (x y : A),
    x * ((a + 1) *: (y + b%:A)) = a *: x * y + (a * b) *: x + x * y + b *: x.
Proof.
move=> R A a b x y.
by elpi ring.
Qed.

Goal forall (R : pzRingType) (A : pzAlgType R) (a b : R) (x y : A),
    x * ((a - 1) *: (y + b%:A)) = a *: x * y + (a * b) *: x - (x * y + b *: x).
Proof.
move=> R A a b x y.
by elpi ring.
Qed.

End Examples.
