From Trocq Require Import Trocq.
From HB Require Import structures.
From Stdlib Require Import BinPos BinNat BinInt.
From mathcomp Require Import ssreflect ssrbool ssrfun eqtype choice.
From mathcomp Require Import rings_modules_and_algebras.
From mathcomp Require Import monalg.
From mathcomp Require Import trocq_ext.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.
Unset Universe Minimization ToSet.

Local Open Scope ring_scope.

Import GRing.Theory.

Section Trocq.

(*
KS: I guess the Trocq instances should be declared in the following way.

Context (Pol : Type) (pol : eqType) (is_norm : pred Pol).
Context (implem : pol -> Pol) (spec : Pol -> pol).
Context (norm_implem : forall p, is_norm (implem p)).
Context (implemK : cancel implem spec).
Context (specK : {in is_norm, cancel spec implem}).

Definition Pol_R (p : pol) (P : Pol) : Type := ((spec P = p) * is_norm P)%type.

Definition RelParam_wW : Hierarchy.Param42b.Rel pol Pol.
Proof.
apply: (Param42b.BuildRel _ _ Pol_R); last first.
  by apply: (Map2b.BuildHas _ _ _ spec) => ? ? [].
unshelve eapply (MkUMap implem).
- by move=> ? ? <-.
- by move=> ? ? [<-]; exact: specK.
by move=> ? ? ?; exact/injective_projections/bool_irrelevance/eq_irrelevance.
Defined.

#[projections(primitive)]
Record Pol_norm :=
  mkPol { Pol_of_Pol_norm :> Pol ; normP : is_norm Pol_of_Pol_norm }.

Definition implem' (p : pol) : Pol_norm := mkPol (norm_implem p).
Definition spec' (P : Pol_norm) : pol := spec (Pol_of_Pol_norm P).
Definition Pol_norm_R (p : pol) (P : Pol_norm) : Type := spec P = p.

Lemma Pol_norm_inj : injective Pol_of_Pol_norm.
Proof.
move=> [P1 normP1] [P2]/= /[swap] <- normP1'.
by congr mkPol; apply: bool_irrelevance.
Qed.

Lemma spec'K : cancel spec' implem'.
Proof. by move=> []? ?; apply/Pol_norm_inj/specK. Qed.

Definition RelParam : Hierarchy.Param44.Rel pol Pol_norm.
Proof.
exists Pol_norm_R; last by unshelve eapply (MkUMap spec').
unshelve eapply (MkUMap implem').
- by move=> ? ? <-; apply: implemK.
- by move=> ? ? <-; apply: spec'K.
by move=> ? ? ?; apply/eq_irrelevance.
Defined.

Definition RelParam_Sym: Hierarchy.Param44.Rel Pol_norm pol.
Proof. exact/Param44_sym/RelParam. Defined.
*)

Variable (I : choiceType).
Variable (C : Type).

Variable (R : nzSemiRingType) (CtoR : C -> R).

Hypothesis PolT : Type -> Type.
Definition Pol := PolT C.
Hypothesis is_norm : pred Pol.
#[projections(primitive)] Record Pol_norm := mkPol {
    Pol_of_Pol_norm :> Pol ;
    normP : is_norm Pol_of_Pol_norm
  }.
Hypothesis monomT : choiceType -> predArgType. (* unused *)
Definition pol : Type := {malg R[I]}.
Hypothesis implem : pol -> Pol.
Hypothesis norm_implem : forall p, is_norm (implem p).
Hypothesis spec : Pol -> pol.
(* KS: I would rename fgK and gf_can to implemK and specK, respectively. *)
Hypothesis fgK : cancel implem spec.
Hypothesis gf_can : {in is_norm, cancel spec implem}.
Hypothesis zeroP' : Pol.
Hypothesis is_norm_zeroP': is_norm zeroP'.
Lemma zeroP : Pol_norm.
Proof. by apply: (@mkPol zeroP' _). Defined.
Definition zero_pol : pol := 0.
Hypothesis same_0 : spec zeroP' = zero_pol.

Hypothesis addPol' : Pol -> Pol -> Pol.
Hypothesis normDP : forall P Q, is_norm P -> is_norm Q -> is_norm (addPol' P Q).

(*
KS: I prefer the refinement relations to take pol and Pol (in general,
proof-oriented and computation-oriented representations) as the first and second
arguments, respectively, and try to stick to the same order as much as possible.
*)
Definition specG : Pol -> pol -> Type := fun P p=> ((spec P = p) * is_norm P)%type.
(*
KS: The relation between Pol_norm and pol (below) should be just the graph of
spec'; we don't need the is_norm condition in the relation.
*)
Let specG_norm : Pol_norm -> pol -> Type := specG.

Definition addpol : pol -> pol -> pol := fun p q => p + q.

Lemma addPol : Pol_norm -> Pol_norm -> Pol_norm.
refine (fun P Q=> _).
unshelve econstructor.
exact: (addPol' P Q).
apply/normDP=> //.
apply (normP P).
apply (normP Q).
Defined.

Hypothesis addP_R : forall P p, specG_norm P p -> forall Q q, specG_norm Q q -> specG_norm (addPol P Q) (addpol p q).
Hypothesis eqbPol'w : Pol -> Pol -> bool.
Hypothesis eqbP_R : forall P p, specG_norm P p -> forall Q q, specG_norm Q q -> (p == q) = eqbPol'w P Q.

Definition implem' : pol -> Pol_norm := fun p=> mkPol (norm_implem p).
Definition spec' : Pol_norm -> pol := spec \o Pol_of_Pol_norm.

Lemma Pol_norm_inj : forall (P1 P2 : Pol_norm), (Pol_of_Pol_norm P1) = (Pol_of_Pol_norm P2) -> P1 = P2.
Proof.
move=> []P1 pnorm1 []P2 pnorm2 /= Peq.
case: _  /Peq pnorm2=> pnorm2.
by congr mkPol; apply bool_irrelevance.
Qed.

Lemma g'f'_can : cancel spec' implem'.
Proof.
by move=> []? ?; apply/Pol_norm_inj/gf_can.
Qed.

Definition iso : @Iso.type Pol_norm pol.
Proof.
unshelve econstructor.
exact: spec'.
exact: implem'.
exact: g'f'_can.
exact: fgK.
Defined.

Definition _RelParam_Sym : Hierarchy.Param44.Rel Pol_norm pol .
Proof. by apply Iso.toParam; apply iso. Defined.

Lemma Ty_conj : forall p P, _RelParam_Sym P p -> specG_norm P p.
Proof. by move=> p []P P_norm; split=> //. Defined.

Lemma conj_Ty : forall p P, specG_norm P p -> _RelParam_Sym P p.
Proof. by move=> p P []. Defined.

Definition RelParam_Sym : Hierarchy.Param44.Rel Pol_norm pol.
Proof.
eexists.
unshelve eapply (eq_Map4 _ (Param44.covariant _ _ _RelParam_Sym)).
move=> a b.
unshelve eexists.
by apply: conj_Ty.
unshelve eexists.
by apply: Ty_conj.
by case=> eq pP; congr pair=> //=; apply eq_irrelevance.
(* TODO: generalize proof *)
unshelve eapply (eq_Map4 _ (Param44.contravariant _ _ _RelParam_Sym)).
move=> a b.
unshelve eexists.
by apply: conj_Ty.
unshelve eexists.
by apply: Ty_conj.
by case=> eq pP; congr pair=> //=; apply eq_irrelevance.
Defined.

Definition RelParam: Hierarchy.Param44.Rel pol Pol_norm.
Proof. by apply Param44_sym; apply RelParam_Sym. Defined.

(*
KS: IIUC, the code below composes two relations (between pol and Pol_norm, and
then between Pol_norm and Pol) to relate pol and Pol, but this construction
seems to have a few issues:
- the relation between Pol_norm and Pol uses zeroP' as the "default value" of
  Pol_norm,
- The relation between pol and Pol should be specG above, but it's probably not
  the case.
*)
Definition RelPolW : Hierarchy.Param42b.Rel Pol_norm Pol.
Proof.
unshelve apply: Rsub.
exact: Pol_of_Pol_norm.
exact: is_norm.
exact: mkPol.
exact: zeroP'.
exact: normP.
by [].
exact: Pol_norm_inj.
by [].
Defined.

Definition RelParam_wW : Hierarchy.Param42b.Rel pol Pol.
Proof. by apply (Param42b_trans RelParam RelPolW). Defined.

Section operations.

  Definition zero_RR_w : RelParam_wW zero_pol zeroP'.
  Proof. exists (zeroP); split=> //. Defined.

  Lemma add_R : forall p P, RelParam p P -> forall Q q, RelParam q Q ->
                                                    RelParam (addpol p q) (addPol P Q).
  Proof. by move=> P p pR Q q qR; apply addP_R. Defined.

  Lemma add_R_w : forall p P, RelParam_wW p P -> forall q Q, RelParam_wW q Q ->
                                                      RelParam_wW (addpol p q) (addPol' P Q).
  Proof. by apply/op_R; first by move=> s1 t1 r1 s2 t2 r2; apply (add_R r1 r2). Defined.

  Definition eqbPol' : Pol -> Pol -> Type := eqbPol'w.
  Definition eqbPolw : Pol_norm -> Pol_norm -> bool := eqbPol'w.
  Definition eqbPol : Pol_norm -> Pol_norm -> Type := eqbPol'w.
  Definition eqbpolw : pol -> pol -> bool := fun p q => (p == q).
  Definition eqbpol : pol -> pol -> Type := eqbpolw.

  Definition eqb_Rw : forall p P, RelParam p P ->
                            forall q Q , RelParam q Q ->
                                   Hierarchy.Param11.Rel (eqbpolw p q) (eqbPolw P Q).
  Proof.
  move=> P p /eqbP_R H Q q.
  move=> /H; rewrite /eqbpol/eqbPol/eqbpolw/eqbPolw=> ->.
  exact: id_Param11.
  Defined.

  Definition eqb_R : forall p P, RelParam p P ->
                            forall q Q , RelParam q Q ->
                                   Hierarchy.Param11.Rel (eqbpol p q) (eqbPol P Q) := eqb_Rw.

  Definition eqb_R_w : forall (p : pol) P, RelParam_wW p P ->
                            forall q (Q : Pol), RelParam_wW q Q ->
                                   Hierarchy.Param11.Rel (eqbpol p q) (eqbPol' P Q).
  Proof. by apply: (pred_R eqb_Rw). Qed.


End operations.
End Trocq.
