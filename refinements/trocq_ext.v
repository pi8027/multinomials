From Trocq Require Import Trocq.
From mathcomp Require Import ssreflect ssrbool ssrfun eqtype.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.

Unset Universe Minimization ToSet.

Section subtype.

    (* T is { u : U | p u} *)
    Variable T U : Type.
    Variable f : T -> U.
    Variable p : pred U.
    Variable TP : forall t, p (f t).
    Variable g : forall u, p u -> T.
    Variable u0 : U.
    Variable u0P : p u0.
    Variable T_inj : forall t1 t2, f t1 = f t2 -> t1 = t2.
    Variable fgK : forall b (bP : p b), f (@g b bP) = b.

    (* graph_of_f_Q *)
    Definition R : T -> U -> Type :=
      fun t u=> ( (f t = u) * p u)%type.

    Definition m := f.
    Lemma mR (a : T) (b : U) (eq : m a = b) : R a b.
    Proof.
    split; first by exact: eq.
    apply: (transport p eq); apply: TP.
    Defined.

    Definition Rm (a : T) (b : U) (r : R a b) : m a = b :=
    (transport _ r.1 erefl).

    Definition mRRmK (a : T) (b : U) (r : R a b) :
            mR (Rm r) = r.
    Proof.
    rewrite /Rm.
    case: r=> eq bP/=; congr pair; last by apply eq_irrelevance.
    by case: _ / eq.
    Defined.

    Lemma com : U -> T.
    Proof.
    move=> u.
    case: (boolP (p u))=> [uP|uPN].
    - exact: (g uP).
    - by apply (g u0P).
    Defined.

    Lemma Rcom (a : U) (b : T) (r : sym_rel R a b): com a = b.
    Proof.
    rewrite /com; case: r=> eq.
    case: _ / eq=> bP.
    refine (match boolP (p (f b)) with AltTrue bP => _ | AltFalse b => _ end).
    - by apply T_inj; apply fgK.
    - by rewrite bP in b.
    Defined.

    Definition Rsub : Hierarchy.Param42b.Rel T U.
    Proof.
    unshelve econstructor.
    exact: R.
    apply (Map4.BuildHas m mR Rm mRRmK).
    apply: (Map2b.BuildHas _ _ _ com Rcom).
    Defined.

End subtype.
Section trans.

    Variable S T U: Type.
    Variable ST : Param44.Rel S T.
    Variable TU : Param42b.Rel T U.

    Definition R_w : Param42b.Rel S U := (Param42b_trans ST TU).

    Lemma op_R (Op' : U -> U -> U) Op op
    (opR: forall s1 t1, ST s1 t1 -> forall s2 t2, ST s2 t2 -> ST (op s1 s2) (Op t1 t2)):
        (forall t1 t2, map TU (Op t1 t2) = Op' (map TU t1) (map TU t2)) ->
        forall s1 u1, R_w s1 u1 -> forall s2 u2, R_w s2 u2 -> R_w (op s1 s2) (Op' u1 u2).
    Proof.
    move=> opw s1 u1 suR1 s2 u2 suR2.
    case: suR1=> t1 [] stR1 tuR1.
    case: suR2=> t2 [] stR2 tuR2.
    eexists; split.
    apply (opR _ _ stR1 _ _ stR2).
    have @e1 := (Param42b.R_in_map _ _ TU _ _ tuR1).
    have @e2 := (Param42b.R_in_map _ _ TU _ _ tuR2).
    apply (transport (fun t=> TU _ (Op' t _)) e1).
    apply (transport (fun t=> TU _ (Op' _ t)) e2).
    by apply map_in_R.
    Defined.

    Lemma pred_R (pu : rel U) (pt : rel T) (ps : rel S)
    (opR: forall s1 t1, ST s1 t1 -> forall s2 t2, ST s2 t2 -> Param11.Rel (ps s1 s2) (pt t1 t2)):
        (forall t1 t2, (pt t1 t2) = pu (map TU t1) (map TU t2)) ->
        forall s1 u1, R_w s1 u1 -> forall s2 u2, R_w s2 u2 ->
        Param11.Rel (ps s1 s2) (pu u1 u2).
    Proof.
    move=> opw s1 u1 suR1 s2 u2 suR2.
    case: suR1=> t1 [] stR1 tuR1.
    case: suR2=> t2 [] stR2 tuR2.
    have @e1 := (Param42b.R_in_map _ _ TU _ _ tuR1).
    have @e2 := (Param42b.R_in_map _ _ TU _ _ tuR2).
    apply (transport (fun t=> _ _ (_ (pu t _))) e1).
    apply (transport (fun t=> _ _ (_ (pu _ t))) e2).
    apply (transport (fun t=> _ _ (_ t)) (opw t1 t2)).
    by apply opR.
    Defined.

End trans.
