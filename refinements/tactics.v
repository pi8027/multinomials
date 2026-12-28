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
  | Opp : t -> t
  | Add : t -> t -> t
  | Mul : t -> t -> t
  | Pow : t -> N -> t
  | Const : C -> t
  | Var : positive -> t.

Context (R : Type).
Context (zeroR oneR : R) (oppR : R -> R) (addR mulR : R -> R -> R).
Context (powR : R -> N -> R).
Context (CtoR : C -> R) (vm : positive -> R).

Fixpoint eval (e : t) {struct e} : R :=
  match e with
  | Zero => zeroR
  | One => oneR
  | Opp e1 => oppR (eval e1)
  | Add e1 e2 => addR (eval e1) (eval e2)
  | Mul e1 e2 => mulR (eval e1) (eval e2)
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
  | Opp : t -> t
  | Add : t -> t -> t
  | Scale : R -> t -> t
  | Var : positive -> t.

Context (U : Type).
Context (zeroU : U) (oppU : U -> U) (addU : U -> U -> U) (scaleU : R -> U -> U).
Context (vm : positive -> U).

Fixpoint eval (e : t) {struct e} : U :=
  match e with
  | Zero => zeroU
  | Opp e1 => oppU (eval e1)
  | Add e1 e2 => addU (eval e1) (eval e2)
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
  | Opp : t -> t
  | Add : t -> t -> t
  | Mul : t -> t -> t
  | Scale : R -> t -> t
  | Pow : t -> N -> t
  | Var : positive -> t.

Context (A : Type).
Context (zeroA oneA : A) (oppA : A -> A) (addA mulA : A -> A -> A).
Context (scaleA : R -> A -> A) (powA : A -> N -> A) (vm : positive -> A).

Fixpoint eval (e : t) {struct e} : A :=
  match e with
  | Zero => zeroA
  | One => oneA
  | Opp e1 => oppA (eval e1)
  | Add e1 e2 => addA (eval e1) (eval e2)
  | Mul e1 e2 => mulA (eval e1) (eval e2)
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

Abbreviation t := (t C).
Abbreviation zeroP := (@zeroP C zeroC).
Abbreviation oneP := (@oneP C oneC).
Abbreviation mkPinjS := (@mkPinjS C).
Abbreviation mkPinjX := (@mkPinjX C eqbC zeroC).
Abbreviation mkXi := (@mkXi C zeroC oneC).
Abbreviation addPC := (@addPC C addC).
Abbreviation addPX := (@addPX C eqbC zeroC).
Abbreviation addPIX := (@addPIX C eqbC zeroC addC).
Abbreviation addP := (@addP C eqbC zeroC addC).
Abbreviation mulPC := (@mulPC C eqbC zeroC oneC mulC).
Abbreviation mulCP := (@mulCP C eqbC zeroC oneC mulC).
Abbreviation mulPI := (@mulPI C eqbC zeroC oneC mulC).
Abbreviation mulPIX := (@mulPIX C eqbC zeroC oneC addC mulC).
Abbreviation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Abbreviation powPpos := (@powPpos C eqbC zeroC oneC addC mulC).
Abbreviation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Abbreviation PtoR := (evalP CtoR vm).

Implicit Types (s : positive) (P Q : t).

(* Normalisation *)
Definition norm :=
  RingSyntax.eval zeroP oneP (fun=> zeroP) addP mulP powPN (@Pc C) mkXi.

Definition eval_aux s :=
  @RingSyntax.eval C R 0 1 (fun=> 0) +%R *%R (fun x n => x ^+ N.to_nat n)
    CtoR (fun i => vm (Pos.pred (Pos.add i s))).
Definition eval :=
  @RingSyntax.eval C R 0 1 (fun=> 0) +%R *%R (fun x n => x ^+ N.to_nat n)
    CtoR vm.

Lemma eval_norm_aux s e : PtoR s (norm e) = eval_aux s e.
Proof.
elim: e => //=.
- by move=> ? <- ? <-; rewrite evalDP.
- by move=> ? <- ? <-; rewrite evalMP.
- by move=> ? <- ?; rewrite evalXPN.
by move=> ?; rewrite eval_mkXi.
Qed.

Lemma eval_norm e : PtoR 1 (norm e) = eval e.
Proof.
rewrite eval_norm_aux; elim: e => //=.
- by move=> ? -> ? ->.
- by move=> ? -> ? ->.
- by move=> ? ->.
by move => ?; rewrite Pos.add_1_r Pos.pred_succ.
Qed.

Lemma sound lhs rhs : eqbP eqbC (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof. by rewrite -!eval_norm; apply/congr_eval. Qed.

End CSemiRing.

Lemma soundN (R : comPzSemiRingType) (vm : positive -> R) lhs rhs :
  eqbP N.eqb (norm N.eqb N0 N.one N.add N.mul lhs)
    (norm N.eqb N0 N.one N.add N.mul rhs) ->
  RingSyntax.eval 0 1 (fun=> 0) +%R  *%R (fun x n => x ^+ N.to_nat n)
    (fun n => (N.to_nat n)%:R) vm lhs =
  RingSyntax.eval 0 1 (fun=> 0) +%R  *%R (fun x n => x ^+ N.to_nat n)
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

Abbreviation t := (t C).
Abbreviation zeroP := (@zeroP C zeroC).
Abbreviation oneP := (@oneP C oneC).
Abbreviation mkXi := (@mkXi C zeroC oneC).
Abbreviation oppP := (@oppP C oppC).
Abbreviation addP := (@addP C eqbC zeroC addC).
Abbreviation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Abbreviation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Abbreviation PtoR := (evalP CtoR vm).

Arguments CPol.evalP : simpl never.

(* Normalisation *)
Definition norm :=
  RingSyntax.eval zeroP oneP oppP addP mulP powPN (@Pc C) mkXi.

Definition eval_aux s :=
  @RingSyntax.eval C R 0 1 -%R +%R *%R (fun x n => x ^+ N.to_nat n)
    CtoR (fun i => vm (Pos.pred (Pos.add i s))).
Definition eval :=
  @RingSyntax.eval C R 0 1 -%R +%R *%R (fun x n => x ^+ N.to_nat n) CtoR vm.

Lemma eval_norm_aux s e : PtoR s (norm e) = eval_aux s e.
Proof.
elim: e => //=.
- by move=> ? <-; rewrite evalNP.
- by move=> ? <- ? <-; rewrite evalDP.
- by move=> ? <- ? <-; rewrite evalMP.
- by move=> ? <- ?; rewrite evalXPN.
by move=> ?; rewrite eval_mkXi.
Qed.

Lemma eval_norm e : PtoR 1 (norm e) = eval e.
Proof.
rewrite eval_norm_aux; elim: e => //=.
- by move=> ? ->.
- by move=> ? -> ? ->.
- by move=> ? -> ? ->.
- by move=> ? ->.
by move => ?; rewrite Pos.add_1_r Pos.pred_succ.
Qed.

Lemma sound lhs rhs : eqbP eqbC (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof. by rewrite -!eval_norm; apply/congr_eval. Qed.

End CRing.

Lemma soundZ (R : comPzRingType) (vm : positive -> R) lhs rhs :
  eqbP Z.eqb (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul lhs)
    (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul rhs) ->
  RingSyntax.eval 0 1 -%R +%R *%R (fun x n => x ^+ N.to_nat n)
    (fun n => (int_of_Z n)%:~R) vm lhs =
  RingSyntax.eval 0 1 -%R +%R *%R (fun x n => x ^+ N.to_nat n)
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

Abbreviation t := (t C).
Abbreviation zeroP := (@zeroP C zeroC).
Abbreviation oneP := (@oneP C oneC).
Abbreviation mkPX := (@mkPX C eqbC zeroC).
Abbreviation mkXi := (@mkXi C zeroC oneC).
Abbreviation addCP := (@addCP C addC).
Abbreviation addPX := (@addPX C eqbC zeroC).
Abbreviation addP := (@addP C eqbC zeroC addC).
Abbreviation mulCP_aux := (@mulCP_aux C eqbC zeroC mulC).
Abbreviation mulCP := (@mulCP C eqbC zeroC oneC mulC).
Abbreviation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Abbreviation powPpos := (@powPpos C eqbC zeroC oneC addC mulC).
Abbreviation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Abbreviation PtoR := (@evalP C R CtoR vm).

Implicit Types (P Q : t).

Definition norm :=
  RingSyntax.eval zeroP oneP (fun=> zeroP) addP mulP powPN (@Pc C) mkXi.

Definition eval :=
  @RingSyntax.eval C R 0 1 (fun=> 0) +%R *%R (fun x n => x ^+ N.to_nat n)
    CtoR vm.

Lemma eval_norm e : PtoR (norm e) = eval e.
Proof.
elim: e => //.
- by move=> /= ? <- ? <-; rewrite evalDP.
- by move=> /= ? <- ? <-; rewrite evalMP.
- by move=> /= ? <- ?; rewrite evalXPN.
by move=> ?; rewrite eval_mkXi.
Qed.

Lemma sound lhs rhs : eqbP eqbC (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof. by rewrite -!eval_norm; apply/congr_eval. Qed.

End NCSemiRing.

Lemma soundN (R : pzSemiRingType) (vm : positive -> R) lhs rhs :
  eqbP N.eqb (norm N.eqb N0 N.one N.add N.mul lhs)
    (norm N.eqb N0 N.one N.add N.mul rhs) ->
  RingSyntax.eval 0 1 (fun=> 0) +%R  *%R (fun x n => x ^+ N.to_nat n)
    (fun n => (N.to_nat n)%:R) vm lhs =
  RingSyntax.eval 0 1 (fun=> 0) +%R  *%R (fun x n => x ^+ N.to_nat n)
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

Abbreviation t := (t C).
Abbreviation zeroP := (@zeroP C zeroC).
Abbreviation oneP := (@oneP C oneC).
Abbreviation mkXi := (@mkXi C zeroC oneC).
Abbreviation oppP := (@oppP C oppC).
Abbreviation addP := (@addP C eqbC zeroC addC).
Abbreviation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Abbreviation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Abbreviation PtoR := (@evalP C R CtoR vm).

Implicit Types (P Q : t).

Definition norm := RingSyntax.eval zeroP oneP oppP addP mulP powPN (@Pc C) mkXi.

Definition eval :=
      @RingSyntax.eval C R 0 1 -%R +%R *%R (fun x n => x ^+ N.to_nat n) CtoR vm.

Lemma eval_norm e : PtoR (norm e) = eval e.
Proof.
elim: e => //.
- by move=> /= ? <-; rewrite evalNP.
- by move=> /= ? <- ? <-; rewrite evalDP.
- by move=> /= ? <- ? <-; rewrite evalMP.
- by move=> /= ? <- ?; rewrite evalXPN.
by move=> ?; rewrite eval_mkXi.
Qed.

Lemma sound lhs rhs : eqbP eqbC (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof. by rewrite -!eval_norm; apply/congr_eval. Qed.

End NCRing.

Lemma soundZ (R : pzRingType) (vm : positive -> R) lhs rhs :
  eqbP Z.eqb (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul lhs)
    (norm Z.eqb Z0 Z.one Z.opp Z.add Z.mul rhs) ->
  RingSyntax.eval 0 1 -%R +%R *%R (fun x n => x ^+ N.to_nat n)
    (fun n => (int_of_Z n)%:~R) vm lhs =
  RingSyntax.eval 0 1 -%R +%R *%R (fun x n => x ^+ N.to_nat n)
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
Abbreviation Pol := (CPol.t C).
Abbreviation eqbP := (@CPol.eqbP C eqbC).
Abbreviation zeroP := (@CPol.zeroP C zeroC).
Abbreviation oneP := (@CPol.oneP C oneC).
Abbreviation addP := (@CPol.addP C eqbC zeroC addC).
Abbreviation mulP := (@CPol.mulP C eqbC zeroC oneC addC mulC).
Abbreviation PtoR := (@CPol.evalP C R CtoR vmR 1).

Let PtoR_D := CPol.evalDP vmR eqbCsound CtoR_0 CtoR_D 1.
Let PtoR_M := CPol.evalMP eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M comm_vmR 1.
Let eqbPsound := CPol.congr_eval vmR eqbCsound 1.

(* Free semimodule *)
Abbreviation Mod := (Mod.t Pol).
Abbreviation eqbM := (@Mod.eqbM Pol eqbP).
Abbreviation zeroM := (@Mod.MO Pol).
Abbreviation mkXi := (@Mod.mkXi Pol oneP).
Abbreviation addM := (@Mod.addM Pol eqbP zeroP addP).
Abbreviation scaleM := (@Mod.scaleM Pol eqbP zeroP mulP).
Abbreviation MtoU := (@Mod.evalM Pol R U PtoR vmU).

Implicit Types (P Q : Pol) (M : Mod).

Definition norm :=
  @ModuleSyntax.eval (RingSyntax.t C) Mod zeroM (fun => zeroM) addM
    (fun e => scaleM (@CSemiRing.norm C eqbC zeroC oneC addC mulC e)) mkXi.

Definition eval_aux s :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 (fun=> 0) +%R
    (fun c v => @CSemiRing.eval C R CtoR vmR c *: v)
    (fun i => vmU (Pos.pred (Pos.add i s))).

Lemma eval_norm_aux s e : MtoU s (norm e) = eval_aux s e.
Proof.
elim: e s => //= [e1 IHe1 e2 IHe2|e1 e2 IHe2|i] s.
- by rewrite -IHe1 -IHe2 Mod.evalDM.
- by rewrite -IHe2 Mod.eval_scaleM// CSemiRing.eval_norm.
by rewrite CPol.eval1P// scale1r addr0.
Qed.

Definition eval :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 (fun=> 0) +%R
    (fun c v => @CSemiRing.eval C R CtoR vmR c *: v) vmU.

Lemma eval_norm e : MtoU 1 (norm e) = eval e.
Proof.
rewrite eval_norm_aux; elim: e => /= [||? -> ? ->|? ? ->|i]//=.
by rewrite Pos.add_1_r Pos.pred_succ.
Qed.

Lemma sound lhs rhs : eqbM (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof. by rewrite -!eval_norm; apply/Mod.congr_eval. Qed.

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
Abbreviation Pol := (CPol.t C).
Abbreviation eqbP := (@CPol.eqbP C eqbC).
Abbreviation zeroP := (@CPol.zeroP C zeroC).
Abbreviation oneP := (@CPol.oneP C oneC).
Abbreviation oppP := (@CPol.oppP C oppC).
Abbreviation addP := (@CPol.addP C eqbC zeroC addC).
Abbreviation mulP := (@CPol.mulP C eqbC zeroC oneC addC mulC).
Abbreviation PtoR := (@CPol.evalP C R CtoR vmR 1).

Let PtoR_N := CPol.evalNP vmR CtoR_N 1.
Let PtoR_D := CPol.evalDP vmR eqbCsound CtoR_0 CtoR_D 1.
Let PtoR_M := CPol.evalMP eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M comm_vmR 1.
Let eqbPsound := CPol.congr_eval vmR eqbCsound 1.

(* Free module *)
Abbreviation Mod := (Mod.t Pol).
Abbreviation eqbM := (@Mod.eqbM Pol eqbP).
Abbreviation zeroM := (@Mod.MO Pol).
Abbreviation mkXi := (@Mod.mkXi Pol oneP).
Abbreviation oppM := (@Mod.oppM Pol oppP).
Abbreviation addM := (@Mod.addM Pol eqbP zeroP addP).
Abbreviation scaleM := (@Mod.scaleM Pol eqbP zeroP mulP).
Abbreviation MtoU := (@Mod.evalM Pol R U PtoR vmU).

Implicit Types (P Q : Pol) (M : Mod).

Definition norm :=
  @ModuleSyntax.eval (RingSyntax.t C) Mod zeroM oppM addM
    (fun e => scaleM (@CRing.norm C eqbC zeroC oneC oppC addC mulC e)) mkXi.

Definition eval_aux s :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 -%R +%R
    (fun c v => @CRing.eval C R CtoR vmR c *: v)
    (fun i => vmU (Pos.pred (Pos.add i s))).

Lemma eval_norm_aux s e : MtoU s (norm e) = eval_aux s e.
Proof.
elim: e s => //= [e1 IHe1|e1 IHe1 e2 IHe2|e1 e2 IHe2|i] s.
- by rewrite -IHe1 Mod.evalNM.
- by rewrite -IHe1 -IHe2 Mod.evalDM.
- by rewrite -IHe2 Mod.eval_scaleM// CRing.eval_norm.
by rewrite CPol.eval1P// scale1r addr0.
Qed.

Definition eval :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 -%R +%R
    (fun c v => @CRing.eval C R CtoR vmR c *: v) vmU.

Lemma eval_norm e : MtoU 1 (norm e) = eval e.
Proof.
rewrite eval_norm_aux; elim: e => /= [|? ->|? -> ? ->|? ? ->|i]//=.
by rewrite Pos.add_1_r Pos.pred_succ.
Qed.

Lemma sound lhs rhs : eqbM (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof. by rewrite -!eval_norm; apply/Mod.congr_eval. Qed.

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
Abbreviation Pol := (NCPol.t C).
Abbreviation eqbP := (@NCPol.eqbP C eqbC).
Abbreviation zeroP := (@NCPol.zeroP C zeroC).
Abbreviation oneP := (@NCPol.oneP C oneC).
Abbreviation addP := (@NCPol.addP C eqbC zeroC addC).
Abbreviation mulP := (@NCPol.mulP C eqbC zeroC oneC addC mulC).
Abbreviation PtoR := (@NCPol.evalP C R CtoR vmR).

Let PtoR_D := NCPol.evalDP vmR eqbCsound CtoR_0 CtoR_D.
Let PtoR_M := NCPol.evalMP eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M comm_vm_CtoR.
Let eqbPsound := NCPol.congr_eval vmR eqbCsound.

(* Free semimodule *)
Abbreviation Mod := (Mod.t Pol).
Abbreviation eqbM := (@Mod.eqbM Pol eqbP).
Abbreviation zeroM := (@Mod.MO Pol).
Abbreviation mkXi := (@Mod.mkXi Pol oneP).
Abbreviation addM := (@Mod.addM Pol eqbP zeroP addP).
Abbreviation scaleM := (@Mod.scaleM Pol eqbP zeroP mulP).
Abbreviation MtoU := (@Mod.evalM Pol R U PtoR vmU).

Implicit Types (P Q : Pol) (M : Mod).

Definition norm :=
  @ModuleSyntax.eval (RingSyntax.t C) Mod zeroM (fun => zeroM) addM
    (fun e => scaleM (@NCSemiRing.norm C eqbC zeroC oneC addC mulC e)) mkXi.

Definition eval_aux s :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 (fun=> 0) +%R
    (fun c v => @NCSemiRing.eval C R CtoR vmR c *: v)
    (fun i => vmU (Pos.pred (Pos.add i s))).

Lemma eval_norm_aux s e : MtoU s (norm e) = eval_aux s e.
Proof.
elim: e s => //= [e1 IHe1 e2 IHe2|e1 e2 IHe2|i] s.
- by rewrite -IHe1 -IHe2 Mod.evalDM.
- by rewrite -IHe2 Mod.eval_scaleM// NCSemiRing.eval_norm.
by rewrite NCPol.eval1P// scale1r addr0.
Qed.

Definition eval :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 (fun=> 0) +%R
    (fun c v => @NCSemiRing.eval C R CtoR vmR c *: v) vmU.

Lemma eval_norm e : MtoU 1 (norm e) = eval e.
Proof.
rewrite eval_norm_aux; elim: e => /= [||? -> ? ->|? ? ->|i]//=.
by rewrite Pos.add_1_r Pos.pred_succ.
Qed.

Lemma sound lhs rhs : eqbM (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof. by rewrite -!eval_norm; apply/Mod.congr_eval. Qed.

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
Abbreviation Pol := (NCPol.t C).
Abbreviation eqbP := (@NCPol.eqbP C eqbC).
Abbreviation zeroP := (@NCPol.zeroP C zeroC).
Abbreviation oneP := (@NCPol.oneP C oneC).
Abbreviation oppP := (@NCPol.oppP C oppC).
Abbreviation addP := (@NCPol.addP C eqbC zeroC addC).
Abbreviation mulP := (@NCPol.mulP C eqbC zeroC oneC addC mulC).
Abbreviation PtoR := (@NCPol.evalP C R CtoR vmR).

Let PtoR_N := NCPol.evalNP vmR CtoR_N.
Let PtoR_D := NCPol.evalDP vmR eqbCsound CtoR_0 CtoR_D.
Let PtoR_M := NCPol.evalMP eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M comm_vm_CtoR.
Let eqbPsound := NCPol.congr_eval vmR eqbCsound.

(* Free module *)
Abbreviation Mod := (Mod.t Pol).
Abbreviation eqbM := (@Mod.eqbM Pol eqbP).
Abbreviation zeroM := (@Mod.MO Pol).
Abbreviation mkXi := (@Mod.mkXi Pol oneP).
Abbreviation oppM := (@Mod.oppM Pol oppP).
Abbreviation addM := (@Mod.addM Pol eqbP zeroP addP).
Abbreviation scaleM := (@Mod.scaleM Pol eqbP zeroP mulP).
Abbreviation MtoU := (@Mod.evalM Pol R U PtoR vmU).

Implicit Types (P Q : Pol) (M : Mod).

Definition norm :=
  @ModuleSyntax.eval (RingSyntax.t C) Mod zeroM oppM addM
    (fun e => scaleM (@NCRing.norm C eqbC zeroC oneC oppC addC mulC e)) mkXi.

Definition eval_aux s :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 -%R +%R
    (fun c v => @NCRing.eval C R CtoR vmR c *: v)
    (fun i => vmU (Pos.pred (Pos.add i s))).

Lemma eval_norm_aux s e : MtoU s (norm e) = eval_aux s e.
Proof.
elim: e s => //= [e1 IHe1|e1 IHe1 e2 IHe2|e1 e2 IHe2|i] s.
- by rewrite -IHe1 Mod.evalNM.
- by rewrite -IHe1 -IHe2 Mod.evalDM.
- by rewrite -IHe2 Mod.eval_scaleM// NCRing.eval_norm.
by rewrite NCPol.eval1P// scale1r addr0.
Qed.

Definition eval :=
  @ModuleSyntax.eval (RingSyntax.t C) U 0 -%R +%R
    (fun c v => @NCRing.eval C R CtoR vmR c *: v) vmU.

Lemma eval_norm e : MtoU 1 (norm e) = eval e.
Proof.
rewrite eval_norm_aux; elim: e => /= [|? ->|? -> ? ->|? ? ->|i]//=.
by rewrite Pos.add_1_r Pos.pred_succ.
Qed.

Lemma sound lhs rhs : eqbM (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof. by rewrite -!eval_norm; apply/Mod.congr_eval. Qed.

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

Let CtoA := GRing.in_alg A \o CtoR.
Let eqbCsound' c c' : eqbC c c' -> CtoA c = CtoA c'.
Proof. by rewrite /CtoA/= => /eqbCsound->. Qed.
Let CtoA_0 : CtoA zeroC = 0. Proof. by rewrite /CtoA/= CtoR_0 scale0r. Qed.
Let CtoA_1 : CtoA oneC = 1.  Proof. by rewrite /CtoA/= CtoR_1 scale1r. Qed.
Let CtoA_D : {morph CtoA : x y / addC x y >-> x + y}.
Proof. by move=> ? ?; rewrite /CtoA/= CtoR_D scalerDl. Qed.
Let CtoA_M : {morph CtoA : x y / mulC x y >-> x * y}.
Proof. by move=> ? ?; rewrite /CtoA/= CtoR_M mulr_algl scalerA. Qed.

(* Commutative polynomials *)
Abbreviation CPol := (CPol.t C).
Abbreviation eqbCP := (@CPol.eqbP C eqbC).
Abbreviation zeroCP := (@CPol.zeroP C zeroC).
Abbreviation oneCP := (@CPol.oneP C oneC).
Abbreviation addCP := (@CPol.addP C eqbC zeroC addC).
Abbreviation mulCP := (@CPol.mulP C eqbC zeroC oneC addC mulC).
Abbreviation CPtoR := (@CPol.evalP C R CtoR vmR 1).

Let commAR (x : R) (y : A) : GRing.comm y x%:A.
Proof. exact/commr_sym/comm_alg. Qed.

Let eqbCPsound (P Q : CPol) : eqbCP P Q -> (CPtoR P)%:A = (CPtoR Q)%:A :> A.
Proof. by move=> /CPol.congr_eval ->. Qed.

Abbreviation CPtoA := (@CPol.evalP C A CtoA (vmR \; *:%R^~ 1) 1).

Lemma CPtoAE (P : CPol) : CPtoA P = (CPtoR P)%:A.
Proof.
elim: P xH => //= i j P IHP Q IHQ s.
by rewrite -in_algE rmorphD rmorphM rmorphXn/=; congr (_ * _ + _).
Qed.

Let CPtoR_D : {morph GRing.in_alg A \o CPtoR : x y / addCP x y >-> x + y}.
Proof. by move=> ? ? /=; rewrite -!CPtoAE CPol.evalDP. Qed.

Let CPtoR_M : {morph GRing.in_alg A \o CPtoR : x y / mulCP x y >-> x * y}.
Proof. by move=> ? ? /=; rewrite -!CPtoAE CPol.evalMP /=. Qed.

(* Non-commutative polynomials over commutative polynomials *)
Abbreviation Pol := (NCPol.t CPol).
Abbreviation eqbNP := (@NCPol.eqbP CPol eqbCP).
Abbreviation Pc := (fun c => @NCPol.Pc CPol (@CPol.Pc C c)).
Abbreviation mkNXi := (@NCPol.mkXi CPol zeroCP oneCP).
Abbreviation zeroNP := (@NCPol.zeroP CPol zeroCP).
Abbreviation oneNP := (@NCPol.oneP CPol oneCP).
Abbreviation addNP := (@NCPol.addP CPol eqbCP zeroCP addCP).
Abbreviation mulCNP := (@NCPol.mulCP CPol eqbCP zeroCP oneCP mulCP).
Abbreviation mulNP := (@NCPol.mulP CPol eqbCP zeroCP oneCP addCP mulCP).
Abbreviation powNPN := (@NCPol.powPN CPol eqbCP zeroCP oneCP addCP mulCP).
Abbreviation NPtoA := (@NCPol.evalP CPol A (fun e => (CPtoR e)%:A) vmA).

Implicit Types (P Q : Pol).

Definition norm :=
  @AlgebraSyntax.eval (RingSyntax.t C) Pol
    zeroNP oneNP (fun => zeroNP) addNP mulNP
    (fun e => mulCNP (@CSemiRing.norm C eqbC zeroC oneC addC mulC e))
    powNPN mkNXi.

Definition eval :=
  @AlgebraSyntax.eval (RingSyntax.t C) A
    0 1 (fun=> 0) +%R *%R (fun c a => @CSemiRing.eval C R CtoR vmR c *: a)
    (fun x n => x ^+ N.to_nat n) vmA.

Lemma eval_norm e : NPtoA (norm e) = eval e.
Proof.
elim: e => //= [? <- ? <-|? <- ? <-| e ? <-|? <- ?|?].
- exact: NCPol.evalDP.
- exact: NCPol.evalMP.
- rewrite NCPol.evalMCP// -CPtoAE -[RHS]mulr_algl CSemiRing.eval_norm//=.
  congr *%R; elim: e => //=[||_ _|? -> ? ->|? -> ? ->|? -> ?].
  + by rewrite scale0r.
  + by rewrite scale1r.
  + by rewrite scale0r.
  + by rewrite scalerDl.
  + by rewrite -[RHS]in_algE rmorphM.
  by rewrite -[RHS]in_algE rmorphXn.
- exact: NCPol.evalXPN.
by rewrite NCPol.eval_mkXi// (CPol.eval0P, CPol.eval1P)// (scale0r, scale1r).
Qed.

Lemma sound lhs rhs : eqbNP (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof. by rewrite -!eval_norm; apply/NCPol.congr_eval. Qed.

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

Let CtoA := GRing.in_alg A \o CtoR.
Let eqbCsound' c c' : eqbC c c' -> CtoA c = CtoA c'.
Proof. by rewrite /CtoA/= => /eqbCsound->. Qed.
Let CtoA_0 : CtoA zeroC = 0. Proof. by rewrite /CtoA/= CtoR_0 scale0r. Qed.
Let CtoA_1 : CtoA oneC = 1.  Proof. by rewrite /CtoA/= CtoR_1 scale1r. Qed.
Let CtoA_N : {morph CtoA : x / oppC x >-> - x}.
Proof. by move=> ?; rewrite /CtoA/= CtoR_N scaleNr. Qed.
Let CtoA_D : {morph CtoA : x y / addC x y >-> x + y}.
Proof. by move=> ? ?; rewrite /CtoA/= CtoR_D scalerDl. Qed.
Let CtoA_M : {morph CtoA : x y / mulC x y >-> x * y}.
Proof. by move=> ? ?; rewrite /CtoA/= CtoR_M mulr_algl scalerA. Qed.

(* Commutative polynomials *)
Abbreviation CPol := (CPol.t C).
Abbreviation eqbCP := (@CPol.eqbP C eqbC).
Abbreviation zeroCP := (@CPol.zeroP C zeroC).
Abbreviation oneCP := (@CPol.oneP C oneC).
Abbreviation oppCP := (@CPol.oppP C oppC).
Abbreviation addCP := (@CPol.addP C eqbC zeroC addC).
Abbreviation mulCP := (@CPol.mulP C eqbC zeroC oneC addC mulC).
Abbreviation CPtoR := (@CPol.evalP C R CtoR vmR 1).

Let commAR (x : R) (y : A) : GRing.comm y x%:A.
Proof. exact/commr_sym/comm_alg. Qed.

Let eqbCPsound (P Q : CPol) : eqbCP P Q -> (CPtoR P)%:A = (CPtoR Q)%:A :> A.
Proof. by move=> /CPol.congr_eval ->. Qed.

Abbreviation CPtoA := (@CPol.evalP C A CtoA (vmR \; *:%R^~ 1) 1).

Let CPtoAE := SemiAlgebra.CPtoAE CtoR vmR A.

Let CPtoR_N : {morph GRing.in_alg A \o CPtoR : x / oppCP x >-> - x}.
Proof. by move=> ? /=; rewrite -!CPtoAE CPol.evalNP. Qed.

Let CPtoR_D : {morph GRing.in_alg A \o CPtoR : x y / addCP x y >-> x + y}.
Proof. by move=> ? ? /=; rewrite -!CPtoAE CPol.evalDP. Qed.

Let CPtoR_M : {morph GRing.in_alg A \o CPtoR : x y / mulCP x y >-> x * y}.
Proof. by move=> ? ? /=; rewrite -!CPtoAE CPol.evalMP /=. Qed.

(* Non-commutative polynomials over commutative polynomials *)
Abbreviation Pol := (NCPol.t CPol).
Abbreviation eqbNP := (@NCPol.eqbP CPol eqbCP).
Abbreviation Pc := (fun c => @NCPol.Pc CPol (@CPol.Pc C c)).
Abbreviation mkNXi := (@NCPol.mkXi CPol zeroCP oneCP).
Abbreviation zeroNP := (@NCPol.zeroP CPol zeroCP).
Abbreviation oneNP := (@NCPol.oneP CPol oneCP).
Abbreviation oppNP := (@NCPol.oppP CPol oppCP).
Abbreviation addNP := (@NCPol.addP CPol eqbCP zeroCP addCP).
Abbreviation mulCNP := (@NCPol.mulCP CPol eqbCP zeroCP oneCP mulCP).
Abbreviation mulNP := (@NCPol.mulP CPol eqbCP zeroCP oneCP addCP mulCP).
Abbreviation powNPN := (@NCPol.powPN CPol eqbCP zeroCP oneCP addCP mulCP).
Abbreviation NPtoA := (@NCPol.evalP CPol A (fun e => (CPtoR e)%:A) vmA).

Implicit Types (P Q : Pol).

Definition norm :=
  @AlgebraSyntax.eval (RingSyntax.t C) Pol
    zeroNP oneNP oppNP addNP mulNP
    (fun e => mulCNP (@CRing.norm C eqbC zeroC oneC oppC addC mulC e))
    powNPN mkNXi.

Definition eval :=
  @AlgebraSyntax.eval (RingSyntax.t C) A
    0 1 -%R +%R *%R (fun c a => @CRing.eval C R CtoR vmR c *: a)
    (fun x n => x ^+ N.to_nat n) vmA.

Lemma eval_norm e : NPtoA (norm e) = eval e.
Proof.
elim: e => //= [? <-|? <- ? <-|? <- ? <-|e ? <-|? <- ?|?].
- exact: NCPol.evalNP.
- exact: NCPol.evalDP.
- exact: NCPol.evalMP.
- rewrite NCPol.evalMCP// -CPtoAE -[RHS]mulr_algl CRing.eval_norm//=.
  congr *%R; elim: e => //=[||? ->|? -> ? ->|? -> ? ->|? -> ?].
  + by rewrite scale0r.
  + by rewrite scale1r.
  + by rewrite scaleNr.
  + by rewrite scalerDl.
  + by rewrite -[RHS]in_algE rmorphM.
  by rewrite -[RHS]in_algE rmorphXn.
- exact: NCPol.evalXPN.
by rewrite NCPol.eval_mkXi// (CPol.eval0P, CPol.eval1P)// (scale0r, scale1r).
Qed.

Lemma sound lhs rhs : eqbNP (norm lhs) (norm rhs) -> eval lhs = eval rhs.
Proof. by rewrite -!eval_norm; apply/NCPol.congr_eval. Qed.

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
pred build.opp term -> term.
pred build.add term, term -> term.
pred build.mul term, term -> term.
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
quote {{ @GRing.opp lp:R lp:In1 }} Out VM :-
  coq.unify-eq R { basezmodule } ok, !,
  quote In1 Out1 VM,
  build.opp Out1 Out.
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
  ([(flag.semi :- !, fail),
    (semiring SemiRing :- !),
    (zmodule Zmodule :- !),
    (basezmodule BaseZmodule :- !),
    (baseaddumagma BaseAddUMagma :- !),
    (baseaddmagma BaseAddMagma :- !),
    (build.zero {{ @RingSyntax.Zero Z }} :- !),
    (build.one {{ @RingSyntax.One Z }} :- !),
    (pi In\ build.opp In {{ @RingSyntax.Opp Z lp:In }} :- !),
    (pi In1 In2\
       build.add In1 In2 {{ @RingSyntax.Add Z lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       build.mul In1 In2 {{ @RingSyntax.Mul Z lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       build.pow In1 In2 {{ @RingSyntax.Pow Z lp:In1 lp:In2 }} :- !),
    (pi In Out\ build.N-constant In Out :- !, fail),
    (pi In\ build.Z-constant In {{ @RingSyntax.Const Z lp:In }} :- !),
    (pi In\ build.variable In {{ @RingSyntax.Var Z lp:In }} :- !)]
    ==> quote LHS OutLHS VM, quote RHS OutRHS VM), !,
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
  ([(flag.semi :- !),
    (semiring SemiRing :- !),
    (pi In\ zmodule In :- !, fail),
    (pi In\ basezmodule In :- !, fail),
    (baseaddumagma BaseAddUMagma :- !),
    (baseaddmagma BaseAddMagma :- !),
    (build.zero {{ @RingSyntax.Zero N }} :- !),
    (build.one {{ @RingSyntax.One N }} :- !),
    (pi In Out\ build.opp In Out :- !, fail),
    (pi In1 In2\
       build.add In1 In2 {{ @RingSyntax.Add N lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       build.mul In1 In2 {{ @RingSyntax.Mul N lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       build.pow In1 In2 {{ @RingSyntax.Pow N lp:In1 lp:In2 }} :- !),
    (pi In\ build.N-constant In {{ @RingSyntax.Const N lp:In }} :- !),
    (pi In\ build.variable In {{ @RingSyntax.Var N lp:In }} :- !)]
    ==> quote LHS OutLHS VM, quote RHS OutRHS VM), !,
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
pred build.opp term -> term.
pred build.add term, term -> term.
pred build.mul term, term -> term.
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
quote {{ @GRing.opp lp:A lp:In1 }} Out VMR VMM :-
  coq.unify-eq A { basezmodule } ok, !,
  quote In1 Out1 VMR VMM,
  build.opp Out1 Out.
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
  ([(flag.semi :- !, fail),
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
    (pi In\ build.opp In {{ @AlgebraSyntax.Opp (RingSyntax.t Z) lp:In }} :- !),
    (pi In1 In2\
       build.add In1 In2 {{ @AlgebraSyntax.Add (RingSyntax.t Z) lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       build.mul In1 In2 {{ @AlgebraSyntax.Mul (RingSyntax.t Z) lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       build.scale In1 In2 {{ @AlgebraSyntax.Scale (RingSyntax.t Z) lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       build.pow In1 In2 {{ @AlgebraSyntax.Pow (RingSyntax.t Z) lp:In1 lp:In2 }} :- !),
    (pi In\ build.variable In {{ @AlgebraSyntax.Var (RingSyntax.t Z) lp:In }} :- !),
    (ring.build.zero {{ @RingSyntax.Zero Z }} :- !),
    (ring.build.one {{ @RingSyntax.One Z }} :- !),
    (pi In\ ring.build.opp In {{ @RingSyntax.Opp Z lp:In }} :- !),
    (pi In1 In2\
       ring.build.add In1 In2 {{ @RingSyntax.Add Z lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       ring.build.mul In1 In2 {{ @RingSyntax.Mul Z lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       ring.build.pow In1 In2 {{ @RingSyntax.Pow Z lp:In1 lp:In2 }} :- !),
    (pi In Out\ ring.build.N-constant In Out :- !, fail),
    (pi In\ ring.build.Z-constant In {{ @RingSyntax.Const Z lp:In }} :- !),
    (pi In\ ring.build.variable In {{ @RingSyntax.Var Z lp:In }} :- !)]
    ==> quote LHS OutLHS VMR VMA, quote RHS OutRHS VMR VMA), !,
  varmap.close VMR,
  varmap.list->vm ScTy VMR VMR',
  varmap.close VMA,
  varmap.list->vm Ty VMA VMA',
  coq.ltac.call-with-error "module_reflection"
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
  ([(flag.semi :- !),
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
    (pi In Out\ build.opp In Out :- !, fail),
    (pi In1 In2\
       build.add In1 In2 {{ @AlgebraSyntax.Add (RingSyntax.t N) lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       build.mul In1 In2 {{ @AlgebraSyntax.Mul (RingSyntax.t N) lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       build.scale In1 In2 {{ @AlgebraSyntax.Scale (RingSyntax.t N) lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       build.pow In1 In2 {{ @AlgebraSyntax.Pow (RingSyntax.t N) lp:In1 lp:In2 }} :- !),
    (pi In\ build.variable In {{ @AlgebraSyntax.Var (RingSyntax.t N) lp:In }} :- !),
    (ring.build.zero {{ @RingSyntax.Zero N }} :- !),
    (ring.build.one {{ @RingSyntax.One N }} :- !),
    (pi In Out\ ring.build.opp In Out :- !, fail),
    (pi In1 In2\
       ring.build.add In1 In2 {{ @RingSyntax.Add N lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       ring.build.mul In1 In2 {{ @RingSyntax.Mul N lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       ring.build.pow In1 In2 {{ @RingSyntax.Pow N lp:In1 lp:In2 }} :- !),
    (pi In\ ring.build.N-constant In {{ @RingSyntax.Const N lp:In }} :- !),
    (pi In Out\ ring.build.Z-constant In Out :- !, fail),
    (pi In\ ring.build.variable In {{ @RingSyntax.Var N lp:In }} :- !)]
    ==> quote LHS OutLHS VMR VMA, quote RHS OutRHS VMR VMA), !,
  varmap.close VMR,
  varmap.list->vm ScTy VMR VMR',
  varmap.close VMA,
  varmap.list->vm Ty VMA VMA',
  coq.ltac.call-with-error "module_reflection"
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
  ([(flag.semi :- !, fail),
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
    (pi In\ build.opp In {{ @ModuleSyntax.Opp (RingSyntax.t Z) lp:In }} :- !),
    (pi In1 In2\
       build.add In1 In2 {{ @ModuleSyntax.Add (RingSyntax.t Z) lp:In1 lp:In2 }} :- !),
    (pi In1 In2 Out\ build.mul In1 In2 Out :- !, fail),
    (pi In1 In2\
       build.scale In1 In2 {{ @ModuleSyntax.Scale (RingSyntax.t Z) lp:In1 lp:In2 }} :- !),
    (pi In1 In2 Out\ build.pow In1 In2 Out :- !, fail),
    (pi In\ build.variable In {{ @ModuleSyntax.Var (RingSyntax.t Z) lp:In }} :- !),
    (ring.build.zero {{ @RingSyntax.Zero Z }} :- !),
    (ring.build.one {{ @RingSyntax.One Z }} :- !),
    (pi In\ ring.build.opp In {{ @RingSyntax.Opp Z lp:In }} :- !),
    (pi In1 In2\
       ring.build.add In1 In2 {{ @RingSyntax.Add Z lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       ring.build.mul In1 In2 {{ @RingSyntax.Mul Z lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       ring.build.pow In1 In2 {{ @RingSyntax.Pow Z lp:In1 lp:In2 }} :- !),
    (pi In Out\ ring.build.N-constant In Out :- !, fail),
    (pi In\ ring.build.Z-constant In {{ @RingSyntax.Const Z lp:In }} :- !),
    (pi In\ ring.build.variable In {{ @RingSyntax.Var Z lp:In }} :- !)]
    ==> quote LHS OutLHS VMR VMM, quote RHS OutRHS VMR VMM), !,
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
  ([(flag.semi :- !),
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
    (pi In Out\ build.opp In Out :- !, fail),
    (pi In1 In2\
       build.add In1 In2 {{ @ModuleSyntax.Add (RingSyntax.t N) lp:In1 lp:In2 }} :- !),
    (pi In1 In2 Out\ build.mul In1 In2 Out :- !, fail),
    (pi In1 In2\
       build.scale In1 In2 {{ @ModuleSyntax.Scale (RingSyntax.t N) lp:In1 lp:In2 }} :- !),
    (pi In1 In2 Out\ build.pow In1 In2 Out :- !, fail),
    (pi In\ build.variable In {{ @ModuleSyntax.Var (RingSyntax.t N) lp:In }} :- !),
    (ring.build.zero {{ @RingSyntax.Zero N }} :- !),
    (ring.build.one {{ @RingSyntax.One N }} :- !),
    (pi In Out\ ring.build.opp In Out :- !, fail),
    (pi In1 In2\
       ring.build.add In1 In2 {{ @RingSyntax.Add N lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       ring.build.mul In1 In2 {{ @RingSyntax.Mul N lp:In1 lp:In2 }} :- !),
    (pi In1 In2\
       ring.build.pow In1 In2 {{ @RingSyntax.Pow N lp:In1 lp:In2 }} :- !),
    (pi In\ ring.build.N-constant In {{ @RingSyntax.Const N lp:In }} :- !),
    (pi In Out\ ring.build.Z-constant In Out :- !, fail),
    (pi In\ ring.build.variable In {{ @RingSyntax.Var N lp:In }} :- !)]
    ==> quote LHS OutLHS VMR VMM, quote RHS OutRHS VMR VMM), !,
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
          [trm {{ @NCSemiModule.soundN }}, trm ScSemiRing, trm LSemiModule,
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
