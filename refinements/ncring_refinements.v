From HB Require Import structures.
From Stdlib Require Import BinPos BinNat BinInt.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import bigop nmodule rings_modules_and_algebras.
From mathcomp Require Import finmap monalg.
From mathcomp Require Import BinInt_ext ncring_base.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Uniform Inductive Parameters.

Local Open Scope ring_scope.

Import GRing.Theory.

Local Arguments Pos.add : simpl never.

(************************************************************)
(* Refinements for multivariate non-commutative polynomials *)
(************************************************************)
Module NCPol.
Import NCPol.

Local Arguments NCPol.evalP : clear simpl.

(* The normal form condition of NCPol.t *)
Section NormalForm.
Context (C : Type) (is_normC : pred C) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (oppC : C -> C) (addC mulC : C -> C -> C).

Notation t := (t C).
Notation eqbP := (eqbP eqbC).
Notation zeroP := (@zeroP C zeroC).
Notation oneP := (@oneP C oneC).
Notation mkXi := (@mkXi C zeroC oneC).
Notation mkPX := (@mkPX C eqbC zeroC).
Notation oppP := (@oppP C oppC).
Notation addCP := (@addCP C addC).
Notation addPX := (@addPX C eqbC zeroC).
Notation addP := (@addP C eqbC zeroC addC).
Notation mulCP_aux := (@mulCP_aux C eqbC zeroC mulC).
Notation mulCP := (@mulCP C eqbC zeroC oneC mulC).
Notation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Notation powPpos := (@powPpos C eqbC zeroC oneC addC mulC).
Notation powPN := (@powPN C eqbC zeroC oneC addC mulC).

Implicit Types (P Q : t).

(* [is_norm_aux i P] returns [true] if [P] is not left-divisible by [X_i].    *)
Definition is_norm_aux (i : positive) P : bool :=
  match P with
  | Pc c => ~~ eqbC c zeroC
  | PX j _ _ (Pc c) => ~~ (Pos.eqb i j && eqbC c zeroC)
  | _ => true
  end.

Fixpoint is_norm_rec (b :positive) P : bool :=
  match P with
  | Pc c => is_normC c
  | PX i n P Q =>
    [&& Pos.leb b i, is_norm_aux i P,
      is_norm_rec 1 P & is_norm_rec (Pos.succ i) Q]
  end.

Definition is_norm : t -> bool := is_norm_rec 1.

Lemma is_norm_recW b b' P : Pos.leb b' b -> is_norm_rec b P -> is_norm_rec b' P.
Proof.
case: P => //= i n P Q /Pos.leb_spec0 leb /and4P[/Pos.leb_spec0 + -> -> ->]/=.
by move=> /(Pos.le_trans _ _ _ leb) /Pos.leb_spec0 ->.
Qed.

Lemma is_normW b P : is_norm_rec b P -> is_norm P.
Proof. exact/is_norm_recW/Pos_leb_1_l. Qed.

Context (oneCneq0 : ~~ eqbC oneC zeroC).
Context (opp_eq0 : forall c, is_normC c -> eqbC (oppC c) zeroC = eqbC c zeroC).
Context (is_normC_0 : is_normC zeroC).
Context (is_normC_1 : is_normC oneC).
Context (is_normC_N : {in is_normC, forall c, is_normC (oppC c)}).
Context (is_normC_D : {in is_normC &, forall c c', is_normC (addC c c')}).
Context (is_normC_M : {in is_normC &, forall c c', is_normC (mulC c c')}).

Lemma norm0P : is_norm zeroP. Proof. exact: is_normC_0. Qed.

Lemma norm1P : is_norm oneP. Proof. exact: is_normC_1. Qed.

Lemma norm_mkXi i : is_norm_rec i (mkXi i).
Proof. by rewrite /is_norm/= Pos.leb_refl oneCneq0 is_normC_1 is_normC_0. Qed.

Lemma norm_mkPX i n P Q :
  is_norm P -> is_norm_rec (Pos.succ i) Q -> is_norm_rec i (mkPX i n P Q).
Proof.
rewrite /is_norm; case: P => [c/=|j m Pl Pr/= /and4P[_]].
  case: ifP => [_ _|/= -> /= -> ->]; last by rewrite Pos.leb_refl.
  exact/is_norm_recW/Pos.leb_spec0/Pos.lt_le_incl/Pos.lt_succ_diag_r.
case: ifPn => /=[/andP[/Pos.eqb_spec<- _] -> -> + ->|+ -> -> -> ->].
  by rewrite Pos.leb_refl.
by rewrite Pos.leb_refl/= Pos_leb_1_l !andbT; case: Pr.
Qed.

Lemma normNP P : is_norm P -> is_norm (oppP P).
Proof.
rewrite /is_norm; elim: P xH => [c _ /is_normC_N|]//=.
move=> i j P IHP Q IHQ b /and4P[-> + HP {b j Q}/IHQ->]; rewrite {}IHP//= andbT.
by case: P HP => /=[c /opp_eq0->|j m Pl [c/= /and4P[_ _ _ /opp_eq0->]|]].
Qed.

Lemma normDCP b c P :
  is_normC c -> is_norm_rec b P -> is_norm_rec b (addCP c P).
Proof.
elim: P b => [c'|i n P _ Q IHQ] b/=; first exact: is_normC_D.
by move=> + /and4P[-> -> ->/=]; apply: IHQ.
Qed.

Lemma normDPX b P i n Q :
  Pos.leb b i -> (forall Q, is_norm Q -> is_norm (addP P Q)) ->
  is_norm P -> is_norm_rec b Q -> is_norm_rec b (addPX addP P i n Q).
Proof.
rewrite /is_norm => + IHP HP.
elim: Q b n => [c|j m Ql IHQl Qr IHQr]/= b n bi.
  by move=> Hc; apply/is_norm_recW/norm_mkPX.
move=> /and4P[bj HQlaux HQl HQr].
have [ltji|ltij|eqij] := Pos_compareP.
- apply/is_norm_recW/norm_mkPX => //; apply/IHQr/HQr.
  exact/Pos.leb_spec0/Pos.le_succ_l/Pos.gt_lt.
- apply/is_norm_recW/norm_mkPX => //=; rewrite HQlaux HQl HQr/= andbT.
  exact/Pos.leb_spec0/Pos.le_succ_l.
have [mn|k mE|k nE] := Z_pos_subP.
- apply/is_norm_recW/norm_mkPX => //; first exact/IHP/HQl.
  by rewrite eqij.
- apply/is_norm_recW/norm_mkPX => //; last by rewrite eqij.
  by apply/IHP/is_norm_recW/norm_mkPX; rewrite // Pos_leb_1_l.
- by apply/is_norm_recW/norm_mkPX => //; apply/IHQl/HQl/Pos_leb_1_l.
Qed.

Lemma normDP P Q : is_norm P -> is_norm Q -> is_norm (addP P Q).
Proof.
rewrite /is_norm; elim: P Q xH => [c|i n Pl IHPl Pr IHPr].
  by move=> ? ?; apply: normDCP.
elim=> [c|j m Ql IHQl Qr IHQr] b/=.
  by move=> /and4P[-> -> ->/=] /[swap]; exact: normDCP.
have [ltji|ltij|{j}<-] := Pos_compareP.
- move=> /= HP /and4P[-> -> -> ?]/=; apply/IHQr => //=.
  case/and4P: HP => /= _ -> -> ->; rewrite !andbT.
  exact/Pos.leb_spec0/Pos.le_succ_l/Pos.gt_lt.
- move=> /= /and4P[-> -> -> ?] HQ/=; apply/IHPr => //=.
  case/and4P: HQ => /= _ -> -> ->; rewrite !andbT.
  exact/Pos.leb_spec0/Pos.le_succ_l.
move=> /and4P[bi HPlaux HPl HPr] /and4P[bj HQlaux HQl HQr].
case: Z_pos_subP => [{m} _|{}m _|k Hk].
- exact/is_norm_recW/norm_mkPX/IHPr/HQr/HPr/IHPl/HQl/HPl.
- apply/is_norm_recW/norm_mkPX/IHPr/HQr/HPr; first exact/bi.
  by apply/IHPl/is_norm_recW/norm_mkPX => //; exact: Pos_leb_1_l.
- apply/is_norm_recW/norm_mkPX/IHPr/HQr/HPr => //.
  apply/normDPX/HQl/HPl; first exact/Pos_leb_1_l.
  by move=> Q; exact/IHPl/HPl.
Qed.

Lemma normMCP c P : is_normC c -> is_norm P -> is_norm (mulCP c P).
Proof.
rewrite /mulCP; case: ifP => // _; case: ifP => // _.
rewrite /is_norm => Hc; elim: P xH => [c'|i n Pl IHPl Pr IHPr]/= b.
  exact: is_normC_M.
move=> /and4P[bi HPlaux HPl HPr].
exact/is_norm_recW/norm_mkPX/IHPr/HPr/IHPl/is_normW/HPl.
Qed.

Lemma normMP P Q : is_norm P -> is_norm Q -> is_norm (mulP P Q).
Proof.
move=> + HQ; elim: P => [c|i n Pl IHPl Pr IHPr]/=.
  by move=> ?; apply/normMCP.
rewrite /is_norm/= => /and4P[bi HPlaux HPl HPr].
apply/normDPX/IHPr/is_normW/HPr => //; last exact/IHPl/HPl.
by move=> ? ?; apply/normDP; first apply/IHPl.
Qed.

Lemma normXPpos P Q p : is_norm P -> is_norm Q -> is_norm (powPpos P Q p).
Proof.
elim: p P Q => [p IHp|p IHp|] P Q HP HQ/=; last exact/normMP.
  exact/normMP/HQ/IHp/HQ/IHp/HQ/HP.
exact/IHp/HQ/IHp/HQ/HP.
Qed.

Lemma normXPN P n : is_norm P -> is_norm (powPN P n).
Proof. by case: n => //= p HP; apply/normXPpos. Qed.

End NormalForm.

(* Refinements *)
Section RefinementsSemiRing.
Context (I : choiceType) (vm : positive -> I).
Context (C : Type) (is_normC : pred C) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (addC mulC : C -> C -> C).
Context (R : pzSemiRingType) (CtoR : C -> R).

Context (vm_inj : injective vm).

(* Context (comm_vm_CtoR : forall i c, GRing.comm (vm i) (CtoR c)). *)
Context (is_normC_0 : is_normC zeroC).
Context (is_normC_1 : is_normC oneC).
Context (is_normC_D : {in is_normC &, forall c c', is_normC (addC c c')}).
Context (is_normC_M : {in is_normC &, forall c c', is_normC (mulC c c')}).

Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (eqbCcomplete : forall c, is_normC c -> forall c', is_normC c' ->
  CtoR c = CtoR c' -> eqbC c c').

Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).

Notation eqbP := (@eqbP C eqbC).
Notation zeroP := (@zeroP C zeroC).
Notation oneP := (@oneP C oneC).
Notation addP := (@addP C eqbC zeroC addC).
Notation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Notation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Notation is_norm_aux := (@is_norm_aux C eqbC zeroC).
Notation is_norm := (@is_norm C is_normC eqbC zeroC).

Lemma eqbCE : forall c, is_normC c -> forall c', is_normC c' ->
  (CtoR c == CtoR c') = eqbC c c'.
Proof. by move=> c ? c' ?; apply/eqP/idP => [/eqbCcomplete->|/eqbCsound]. Qed.

(* The specification function *)
Definition spec : t C -> {malg R[fmonom I]} :=
  evalP (malgC \o CtoR) (fun i => << fmu (vm i) >>).

Definition t_R (p : {malg R[fmonom I]}) (P : t C) : Type :=
  (spec P = p) * is_norm P.

Let eqbPsym : {in is_norm &, symmetric eqbP}.
Proof.
move=> P Q; rewrite 2!unfold_in -2!/(is_norm_rec _ _ _).
elim: P Q xH => [c|i n Pl IHPl Pr IHPr] [c'|i' n' Ql Qr]//=.
  by move=> _ ? ?; rewrite -!eqbCE.
move=> b /and4P[_ _ HPl HPr] /and4P[_ _ HQl HQr].
rewrite (Pos.eqb_sym i) (Pos.eqb_sym n).
case: Pos.eqb_spec HPr HQr => //= {i'}-> HPr HQr.
by rewrite (IHPl _ xH)// (IHPr _ (Pos.succ i)).
Qed.

Lemma eqb_R : forall p P, t_R p P -> forall p' P', t_R p' P' ->
  (p == p') = (eqbP P P').
Proof.
Admitted.

Lemma const_R c : is_normC c -> t_R (CtoR c)%:MP (Pc c).
Proof. by []. Qed.

Lemma zero_R : t_R 0 zeroP.
Proof. by split; rewrite // /spec/= CtoR_0 rmorph0. Qed.

Lemma one_R : t_R 1 oneP.
Proof. by split; rewrite // /spec/= CtoR_1 rmorph1. Qed.

Lemma spec_D : {morph spec : p q / addP p q >-> p + q}.
Proof.
apply/evalDP => /=[? ? /eqbCsound->//||? ?]/=.
  by rewrite CtoR_0 rmorph0.
by rewrite CtoR_D rmorphD.
Qed.

Lemma add_R : forall p P, t_R p P -> forall q Q, t_R q Q ->
  t_R (p + q) (addP P Q).
Proof.
move=> _ P [<- normP] _ Q [<- normQ].
by split; [exact/spec_D | exact/normDP].
Qed.

Lemma spec_M : {morph spec : p q / mulP p q >-> p * q}.
Proof.
apply/evalMP => /=[? ? /eqbCsound->//|||? ?|? ?|? ?]/=.
- by rewrite CtoR_0 rmorph0.
- by rewrite CtoR_1 rmorph1.
- by rewrite CtoR_D rmorphD.
- by rewrite CtoR_M rmorphM.
rewrite /GRing.comm [LHS]fgmulgU [RHS]fgmulUg.
apply/eq_bigr => /= j _; rewrite mul1m mulm1.
by rewrite mcoeffU commr_nat.
Qed.

Lemma mul_R : forall p P, t_R p P -> forall q Q, t_R q Q ->
  t_R (p * q) (mulP P Q).
Proof.
move=> _ P [<- normP] _ Q [<- normQ].
by split; [exact/spec_M | exact/normMP].
Qed.

Lemma spec_Xn P n : spec (powPN P n) = spec P ^+ N.to_nat n.
Proof.
apply/evalXPN => /=[? ? /eqbCsound->//|||? ?|? ?|? ?]/=.
- by rewrite CtoR_0 rmorph0.
- by rewrite CtoR_1 rmorph1.
- by rewrite CtoR_D rmorphD.
- by rewrite CtoR_M rmorphM.
rewrite /GRing.comm [LHS]fgmulgU [RHS]fgmulUg.
apply/eq_bigr => /= j _; rewrite mul1m mulm1.
by rewrite mcoeffU commr_nat.
Qed.

Lemma powN_R : forall p P, t_R p P -> forall n n', N.to_nat n' = n ->
  t_R (p ^+ n) (powPN P n').
Proof.
by move=> _ P [<- normP] _ n <-; split; [exact/spec_Xn | exact/normXPN].
Qed.

End RefinementsSemiRing.

Section RefinementsNzSemiRing.
Context (I : choiceType) (vm : positive -> I) (vm_inv : I -> positive).
Context (C : Type) (is_normC : pred C) (eqbC : C -> C -> bool).
Context (zeroC oneC : C) (addC mulC : C -> C -> C).
Context (R : nzSemiRingType) (CtoR : C -> R) (RtoC : R -> C).

Context (is_normC_C : forall x, is_normC (RtoC x)).
Context (is_normC_0 : is_normC zeroC).
Context (is_normC_1 : is_normC oneC).
Context (is_normC_D : {in is_normC &, forall c c', is_normC (addC c c')}).
Context (is_normC_M : {in is_normC &, forall c c', is_normC (mulC c c')}).

Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (eqbCcomplete : forall c, is_normC c -> forall c', is_normC c' ->
  CtoR c = CtoR c' -> eqbC c c').

Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_1 : CtoR oneC = 1).
Context (CtoR_D : {morph CtoR : x y / addC x y >-> x + y}).
Context (CtoR_M : {morph CtoR : x y / mulC x y >-> x * y}).

Notation eqbP := (@eqbP C eqbC).
Notation mkXi := (@mkXi C zeroC oneC).
Notation zeroP := (@zeroP C zeroC).
Notation oneP := (@oneP C oneC).
Notation addP := (@addP C eqbC zeroC addC).
Notation mulP := (@mulP C eqbC zeroC oneC addC mulC).
Notation powPN := (@powPN C eqbC zeroC oneC addC mulC).
Notation is_norm := (@is_norm C is_normC eqbC zeroC).

Notation spec := (@spec I vm C R CtoR).
Notation t_R := (@t_R I vm C is_normC eqbC zeroC R CtoR).

Let oneCneq0 : ~~ eqbC oneC zeroC.
Proof.
apply/negP => /eqbCsound; rewrite CtoR_0 CtoR_1.
by apply/eqP; rewrite oner_neq0.
Qed.

Let eqb_R (vm_inj : injective vm) :=
  eqb_R vm_inj is_normC_0 is_normC_1 is_normC_D is_normC_M eqbCsound eqbCcomplete CtoR_0.
Let zero_R := zero_R vm eqbC is_normC_0 CtoR_0.
Let one_R := one_R vm eqbC zeroC is_normC_1 CtoR_1.
Let spec_D := spec_D vm eqbCsound CtoR_0 CtoR_D.
Let spec_M := spec_M vm eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M.
Let spec_Xn := spec_Xn vm eqbCsound CtoR_0 CtoR_1 CtoR_D CtoR_M.

(* Here we need to assume the coefficient semiring C/R to be non-trivial.     *)
(* We might be able to remove this assumption by redefining [mkXi] (using     *)
(* [mkPinjX]), but we probably don't want C/R to be a trivial ring anyway.    *)
Lemma var_R i : t_R << fmu (vm i) >> (mkXi i).
Proof.
split; last by apply/is_normW/norm_mkXi; rewrite // oneCneq0.
by rewrite [LHS]eval_mkXi /= ?CtoR_0 ?CtoR_1 ?rmorph0//.
Qed.

(* The implementation function *)
Let implem_monom (m : fmonom I) : t C :=
  foldr (fun i => mulP (mkXi (vm_inv i))) oneP (fmonom_val m).

Definition implem (p : {malg R[fmonom I]}) : t C :=
  foldr (fun m => addP (mulP (Pc (RtoC p@_m)) (implem_monom m)))
    zeroP (msupp p).

Lemma norm_implem p : is_norm (implem p).
Proof.
rewrite /implem; elim: (msupp p : seq _) => //= m supp IHsupp.
apply/normDP/IHsupp/normMCP => //; rewrite /implem_monom.
elim: (m : seq _) => // i {}supp {}IHsupp.
apply/normMP => //; apply/is_normW/norm_mkXi; rewrite // oneCneq0.
Qed.

Lemma implemK : cancel vm_inv vm -> cancel RtoC CtoR -> cancel implem spec.
Proof.
move=> vm_invK RtoCK p.
suff implem_monomK m : spec (implem_monom m) = << m >>.
  rewrite [RHS]monalgE /implem.
  elim: (msupp p : seq _) => [|m supp IHsupp].
    by rewrite /= -zero_R big_nil.
  rewrite spec_D spec_M/= IHsupp big_cons; congr +%R.
  by rewrite implem_monomK /spec/= RtoCK [LHS]fgmulUU mulr1 mul1m.
rewrite /implem_monom [m in RHS]fmonomE.
elim: (m : seq _) => [|i {}m IHm].
  by rewrite /= big_nil CtoR_1.
rewrite spec_M IHm /= expr1 vm_invK CtoR_1 CtoR_0 mulr1 rmorph0 addr0.
by rewrite big_cons [LHS]fgmulUU mul1r.
Qed.

Lemma specK :
  cancel vm_inv vm -> cancel RtoC CtoR ->
  cancel vm vm_inv -> (forall c, is_normC c -> eqbC (RtoC (CtoR c)) c) ->
  forall P, is_norm P -> eqbP (implem (spec P)) P.
Proof.
move=> vm_invK RtoCK vmK CtoRK P HP.
have vm_inj := can_inj vmK.
suff Hl : t_R (spec P) (implem (spec P)).
  by rewrite -(eqb_R vm_inj CtoR_1 CtoR_D CtoR_M Hl (erefl, HP)).
by split; [rewrite implemK | exact: norm_implem].
Qed.

End RefinementsNzSemiRing.

Section RefinementsRing.
Context (I : choiceType) (vm : positive -> I).
Context (C : Type) (is_normC : pred C) (eqbC : C -> C -> bool).
Context (zeroC : C) (oppC : C -> C).
Context (R : pzRingType) (CtoR : C -> R).

Context (is_normC_0 : is_normC zeroC).
Context (is_normC_N : {in is_normC, forall c, is_normC (oppC c)}).

Context (eqbCsound : forall c c', eqbC c c' -> CtoR c = CtoR c').
Context (eqbCcomplete : forall c, is_normC c -> forall c', is_normC c' ->
  CtoR c = CtoR c' -> eqbC c c').

Context (CtoR_0 : CtoR zeroC = 0).
Context (CtoR_N : {morph CtoR : x / oppC x >-> - x}).

Notation oppP := (@oppP C oppC).

Notation spec := (@spec I vm C R CtoR).
Notation t_R := (@t_R I vm C is_normC eqbC zeroC R CtoR).

Let eqbCE := eqbCE eqbCsound eqbCcomplete.

Lemma spec_N : {morph spec : p / oppP p >-> - p}.
Proof. by apply/evalNP => ? /=; rewrite CtoR_N raddfN. Qed.

Lemma opp_R : forall p P, t_R p P -> t_R (- p) (oppP P).
Proof.
move=> _ P [<- normP]; split; first exact/spec_N.
apply/normNP => // c Hc.
by rewrite -!eqbCE//= ?is_normC_N// CtoR_0 CtoR_N oppr_eq0.
Qed.

End RefinementsRing.

End NCPol.
