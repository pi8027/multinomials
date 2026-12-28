From Trocq Require Import Trocq.
From HB Require Import structures.
From Stdlib Require Import BinPos BinNat BinInt.
From mathcomp Require Import ssreflect ssrbool ssrfun eqtype choice.
From mathcomp Require Import rings_modules_and_algebras.
From mathcomp Require Import monalg.
From mathcomp Require Import cring_base cring_refinements.
From mathcomp Require Import trocq_ext trocq_scheme.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.
Unset Universe Minimization ToSet.

Local Open Scope ring_scope.

Import CPol.
Import GRing.Theory.

Section Trocq.

Variable (I : choiceType) (vm : positive -> I) (vm_inv : I -> positive).
Variable (C : Type) (eqbC : C -> C -> bool) (zeroC : C) (oneC : C).
Variable (is_normC : pred C).
Hypothesis inj_vm : injective vm.
Hypothesis is_normC_0 : is_normC zeroC.
Hypothesis is_normC_1 : is_normC oneC.

Hypothesis (addC mulC : C -> C -> C).
Hypothesis is_normC_D : {in is_normC &, forall c c' : C, is_normC (addC c c')}.
Hypothesis is_normC_M : {in is_normC &, forall c c' : C, is_normC (mulC c c')}.

Variable (R : nzSemiRingType) (CtoR : C -> R).
Variable (RtoC : R -> C).
Hypothesis (CtoR_0 : CtoR zeroC = 0).
Hypothesis (CtoR_1 : CtoR oneC = 1).
Hypothesis is_normC_C : (forall x : R, is_normC (RtoC x)).
Hypothesis (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Hypothesis (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).
Hypothesis vm_invlP : cancel vm_inv vm.
Hypothesis vm_invrP : cancel vm vm_inv.
Hypothesis RtoCK : cancel RtoC CtoR.
Hypothesis CtoRK : (forall c, is_normC c -> eqbC (RtoC (CtoR c)) c).
Hypothesis eqbCcorrect : (forall c c' : C, eqbC c c' -> c = c').
Hypothesis (eqbCcomplete : forall c, is_normC c -> forall c', is_normC c' ->
  CtoR c = CtoR c' -> eqbC c c').

Let eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c'.
Proof. by move=> c c' /eqbCcorrect ->. Qed.


Definition is_norm P := CPol.is_norm is_normC eqbC zeroC P.
Definition Pol := trocq_scheme.Pol C CPol.t.
Definition Pol_norm := (trocq_scheme.Pol_norm is_norm).
Definition pol := (trocq_scheme.pol {cmonom I} R).
Definition implem : pol -> Pol := (implem vm_inv eqbC zeroC oneC addC mulC RtoC).
Definition spec : Pol -> pol := (CPol.spec vm CtoR).
Definition Rel : Pol_norm -> pol -> Type :=
  fun P p => t_R vm is_normC eqbC zeroC CtoR p (Pol_of_Pol_norm P).

Lemma norm_implem : forall p, is_norm (implem p).
Proof. by apply/norm_implem/CtoR_1. Qed.

Lemma fgK : cancel implem spec.
Proof. by apply (implemK is_normC_0 is_normC_1). Qed.

Lemma gf_can : {in is_norm, cancel spec implem}.
Proof. by move=> ? ?; apply/(CPol.eqbPcorrect eqbCcorrect)/specK. Qed.

(* Definition RelParam : Pol_norm -> pol -> Type.
 * move=> P p.
 * by apply (RelParam norm_implem fgK gf_can).
 * Defined. *)

Lemma Pol_norm_inj : forall (P1 P2 : Pol_norm),
  (Pol_of_Pol_norm P1) = (Pol_of_Pol_norm P2) -> P1 = P2.
Proof.
move=> []P1 pnorm1 []P2 pnorm2 /= Peq.
case: _  /Peq pnorm2=> pnorm2.
by congr mkPol; apply bool_irrelevance.
Qed.

Definition RelParam : Hierarchy.Param44.Rel pol Pol_norm.
Proof.
unshelve apply: trocq_scheme.RelParam.
exact: implem.
exact: spec.
exact: norm_implem.
exact: fgK.
exact: gf_can.
Defined.

Definition RelParam_Sym : Hierarchy.Param44.Rel Pol_norm pol.
Proof. apply Param44_sym; apply RelParam. Defined.

(*
KS: I found it weird that we need to explicitly declare constants of the boolean
comparison coerced to `Type`. I guess what we actually need is the identity
translation of the `is_true` coercion?
*)
Definition eqbPol'w : Pol -> Pol -> bool := fun P Q => (CPol.eqbP eqbC P Q).
Definition eqbPol' : Pol -> Pol -> Type := eqbPol'w.
Definition eqbPolw : Pol_norm -> Pol_norm -> bool := fun P Q => eqbPol'w (Pol_of_Pol_norm P) (Pol_of_Pol_norm Q).
Definition eqbPol : Pol_norm -> Pol_norm -> Type :=
    fun P Q => eqbPol'w (Pol_of_Pol_norm P) (Pol_of_Pol_norm Q).
Definition eqbpolw : pol -> pol -> bool := fun p q => (p == q).
Definition eqbpol : pol -> pol -> Type := eqbpolw.

Definition zero_pol : pol := zero_pol {cmonom I} R.
Definition zeroP' : Pol := (CPol.zeroP zeroC).
Lemma norm0P : is_norm zeroP'. by []. Qed.
Definition zeroP : Pol_norm := zeroP norm0P.

Definition RelParam_wW : Hierarchy.Param42b.Rel pol Pol.
Proof.
unshelve apply: RelParam_wW.
exact: is_norm.
exact: implem.
exact: spec.
exact: zeroP'.
exact: norm_implem.
exact: fgK.
exact: gf_can.
done.
Defined.

Definition RelParam_wW_Sym : Hierarchy.Param2b4.Rel Pol pol.
Proof. apply Param42b_sym. apply RelParam_wW. Defined.

Section operations.

  Definition zero_R : RelParam zero_pol zeroP.
  Proof. by apply/zero_R. Qed.
  Definition zero_RR : RelParam_Sym zeroP zero_pol := zero_R.

  Definition zero_R_w : RelParam_wW zero_pol zeroP'.
  Proof. by eexists; split; first exact: zero_R. Defined.

  Definition zero_RR_w_Sym : RelParam_wW_Sym zeroP' zero_pol.
  Proof. by eexists; split; first exact: zero_RR. Defined.


  Definition addPol' : Pol -> Pol -> Pol := CPol.addP eqbC zeroC addC.
  Definition addPol : Pol_norm -> Pol_norm -> Pol_norm := addPol (normDP is_normC_0 is_normC_D).
  Definition addpol : pol -> pol -> pol := fun p q => p + q.

  Lemma add_R : forall p P, RelParam p P -> forall q Q, RelParam q Q ->
                                                    RelParam (addpol p q) (addPol P Q).
  Proof. by move=> P p pR Q q qR; apply add_R. Defined.

  Definition add_R_sym : forall p P, RelParam_Sym P p -> forall Q q, RelParam_Sym Q q ->
                                                  RelParam_Sym (addPol P Q) (addpol p q).
  Proof. by move=> P p pR Q q qR; apply add_R. Defined.

  Lemma add_R_w : forall p P, RelParam_wW p P -> forall q Q, RelParam_wW q Q ->
                                                      RelParam_wW (addpol p q) (addPol' P Q).
  Proof. by apply/op_R; first by apply/add_R. Defined.

  Lemma add_R_w_Sym : forall P p, RelParam_wW_Sym P p -> forall Q q, RelParam_wW_Sym Q q ->
                                                    RelParam_wW_Sym (addPol' P Q) (addpol p q).
  Proof. move=> p P pR q Q qR. by apply add_R_w. Defined.

  Definition eqb_R : forall p P, RelParam p P ->
                            forall q Q , RelParam q Q ->
                                   Hierarchy.Param11.Rel (eqbpol p q) (eqbPol P Q).
  Proof.
  apply eqb_Rw.
  move=> P p r Q q s.
  unshelve apply: (@CPol.eqb_R _ vm _ is_normC eqbC _)=> //.
  exact: 0.
  exact: eqbCsound.
  exact: eqbCcomplete.
  - rewrite /t_R -/(spec _).
    case: r=> <-; split=> //.
    rewrite -CtoR_0.
    rewrite /is_norm in b.
    by rewrite (@eqbCcorrect (RtoC (CtoR zeroC)) zeroC _) // CtoRK.
  - rewrite /t_R -/(spec _).
    case: s=> <-; split=> //.
    rewrite -CtoR_0.
    rewrite /is_norm in b.
    by rewrite (@eqbCcorrect (RtoC (CtoR zeroC)) zeroC _) // CtoRK.
  Qed.

  Definition eqb_R_sym : forall P p, RelParam_Sym P p ->
                            forall Q q, RelParam_Sym Q q ->
                                   Hierarchy.Param11.Rel (eqbPol P Q) (eqbpol p q).
  Proof. by move=> p P pR q Q qR; by apply Param11_sym; apply eqb_R. Defined.

  Definition eqb_R_w : forall (p : pol) P, RelParam_wW p P ->
                            forall q (Q : Pol), RelParam_wW q Q ->
                                   Hierarchy.Param11.Rel (eqbpol p q) (eqbPol' P Q).
  Proof. by apply (pred_R eqb_R). Defined.


  Definition eqb_R_w_Sym : forall  P (p : pol), RelParam_wW_Sym P p ->
                            forall (Q : Pol) q, RelParam_wW_Sym Q q ->
                                   Hierarchy.Param11.Rel (eqbPol' P Q) (eqbpol p q).
  Proof. by move=> P p r Q q qR; apply Param11_sym; apply eqb_R_w. Defined.

  Trocq Use RelParam.
  Trocq Use RelParam_Sym.
  (* circunventing weakening *)
  Definition weird' : Hierarchy.Param01.Rel pol Pol := RelParam_wW.
  Definition weird'' : Hierarchy.Param2a0.Rel pol Pol := RelParam_wW.
  Definition weird''' : Hierarchy.Param02b.Rel pol Pol := RelParam_wW.
  Trocq Use RelParam_wW weird'.
  Trocq Use weird''.
  Trocq Use weird'''.
  Trocq Use RelParam_wW_Sym.
  Trocq Use zero_R.
  Trocq Use zero_RR.
  Trocq Use zero_R_w zero_RR_w_Sym.
  Trocq Use add_R add_R_sym.
  Trocq Use add_R_w add_R_w_Sym.
  Trocq Use eqb_R.
  Trocq Use eqb_R_sym.
  Definition weird'''' : forall (p : pol) P, RelParam_wW p P ->
                            forall q (Q : Pol), RelParam_wW q Q ->
                                   Hierarchy.Param01.Rel (eqbpol p q) (eqbPol' P Q) := eqb_R_w.
  Trocq Use eqb_R_w.
  Trocq Use weird''''.
  Trocq Use eqb_R_w_Sym.

Section Pol_norm_and_pol.
Goal (forall (T : Type), Pol_norm -> T).
Proof.
  trocq.
  suff : forall T, pol -> T by [].
  Abort.

Goal (pol).
Proof.
  trocq.
  suff : Pol_norm by [].
  Abort.


  Goal zeroP = zeroP.
  Proof.
    trocq.
  suff : zero_pol = zero_pol by [].
    Abort.

  Goal zero_pol = zero_pol.
  Proof.
  trocq.
  suff: zeroP = zeroP by [].
    Abort.

(* we cannot turn this goal into forall p, p = p only Pol in normal form can be
   turned into a Pol. *)
  Goal (forall (P : Pol_norm) (p : pol), P = P -> p = p).
  Proof.
    trocq.
    Abort.

  Goal (forall (P : Pol_norm), P = P).
  Proof.
    trocq.
    suff : forall P' : pol, P' = P'. by [].
    Abort.

  (* turns an arbitrary pol into an arbitary Pol *)
  Goal (forall (p : pol), p = p).
  Proof.
  trocq.
  suff : forall p' : Pol_norm, p' = p' by [].
    Abort.

  Goal (addpol zero_pol zero_pol) = zero_pol.
  Proof.
    trocq.
    suff: (addPol zeroP zeroP = zeroP) by [].
    Abort.

  Goal (forall P : Pol_norm, addPol P zeroP = P) -> forall (p : pol), addpol p zero_pol = p.
  Proof.
  move=> H.
  trocq.
  exact: H.
  Abort.

  Goal forall p q, (eqbpol q p).
    Proof.
      trocq.
      suff : forall p' q' : Pol_norm, eqbPol q' p'. by [].
      Abort.

  Goal forall P Q, (eqbPol Q P).
  Proof.
    (* NEW *)
    trocq.
    Abort.

  Goal (eqbpol zero_pol zero_pol).
    Proof.
      trocq.
      suff: eqbPol zeroP zeroP. by [].
      Abort.

  Goal (eqbPol zeroP zeroP).
      trocq.
      suff: eqbpol zero_pol zero_pol by [].
      Abort.

    End Pol_norm_and_pol.
    Section Pol_and_pol.

    Goal (forall (T : Type), Pol -> T).
    Proof.
    trocq.
    suff : forall T, pol -> T by [].
    Abort.

    (* We can turn conclusions in pol to conclusions in Pol. *)
    Goal (pol).
    Proof.
    trocq to Pol.
    suff : Pol by [].
    Abort.

    (* we cannot turn this goal into forall p, p = p only Pol in normal form can be
    turned into a Pol. *)
    Goal (forall (P : Pol), P = P).
    Proof.
        Fail trocq.
        Abort.

    (* turns an arbitrary pol into an arbitary Pol *)
    Goal ( (forall (P Q: Pol), P = Q) -> forall (p q : pol), p = q).
    Proof.
    move=> H.
    trocq to (forall (P Q : Pol), P = Q).
    exact: H.
    Qed.

    Goal (zero_pol = zero_pol) -> zeroP' = zeroP'.
    Proof.
    move=> H.
    trocq to (eq zero_pol zero_pol).
    exact: H.
    Qed.

    Goal (zeroP' = zeroP') -> zero_pol = zero_pol.
    Proof.
    move=> H.
    trocq to (zeroP' = zeroP').
    exact: H.
    Qed.

    Goal (addPol' zeroP' zeroP') = zeroP' -> (addpol zero_pol zero_pol) = zero_pol.
    Proof.
    move=> H.
    trocq to (addPol' zeroP' zeroP' = zeroP').
    exact: H.
    Qed.

    Goal (forall P : Pol, addPol' P zeroP' = P) -> forall (p : pol), addpol p zero_pol = p.
    Proof.
    move=> H.
    trocq to (forall P : Pol, addPol' P zeroP' = P).
    exact: H.
    Qed.

    Goal (forall p' q' : Pol, eqbPol' q' p') -> forall p q, (eqbpol q p).
    Proof.
    move=> H.
    trocq to (forall p' q' : Pol, eqbPol' q' p').
    exact: H.
    Qed.

    Goal forall P Q, (eqbPol' Q P).
    Proof.
    Fail trocq. (* not every Pol is a pol *)
    Abort.

    Goal (eqbPol' zeroP' zeroP') -> (eqbpol zero_pol zero_pol).
    Proof.
    move=> H.
    trocq.
    exact: H.
    Qed.

    Goal (eqbpol zero_pol zero_pol) -> (eqbPol' zeroP' zeroP').
    Proof.
    move=> H.
    trocq to (eqbpol zero_pol zero_pol).
    exact: H.
    Qed.
    End Pol_and_pol.

End operations.
End Trocq.
Section TrocqExample.
End TrocqExample.
