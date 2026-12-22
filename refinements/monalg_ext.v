From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import bigop nmodule rings_modules_and_algebras.
From mathcomp Require Import finmap monalg.

(******************************************************************************)
(* This file provides the theory of:                                          *)
(* - division and divisibility of monomials, and                              *)
(* - Euclidean division of polynomials by monomials.                          *)
(* For the moment, these results are separately developed for non-commutative *)
(* monomials/polynomials (the NCMonalg module) and commutative                *)
(* monomials/polynomials (the CMonalg module). Also note that this file       *)
(* provides only left division/divisibility for non-commutative               *)
(* monomials/polynomials.                                                     *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

Import GRing.Theory.

(*****************************************)
(* Non-commutative monomials/polynomials *)
(*****************************************)
Module NCMonalg.
Section NCMonalg.

Context {I : choiceType}.

Implicit Types (m : fmonom I).

(* m2 is left divisible by m1 *)
Definition dvdm m1 m2 : bool := prefix m1 m2.

(* left division of m1 by m2 *)
Definition divm m1 m2 : fmonom I :=
  if dvdm m2 m1 then FMonom (drop (size m2) m1) else m1.

Lemma dvdmE m1 m2 : dvdm m1 m2 = (mulm m1 (divm m2 m1) == m2).
Proof.
apply/idP/eqP => [dvdm|He]; last first.
  by apply/prefixP; exists (divm m2 m1); rewrite -[in LHS]He fmM.
apply/val_inj; rewrite /= fmM /divm dvdm/=.
by move: dvdm => /prefixP[{}m2->]; rewrite drop_cat ltnn subnn drop0.
Qed.

Lemma dvdmP {m1 m2} : reflect (exists m, mulm m1 m = m2) (dvdm m1 m2).
Proof.
apply/(iffP idP) => [|[m <-]].
  by rewrite dvdmE => /eqP<-; exists (divm m2 m1).
by rewrite dvdmE /divm /dvdm fmM prefix_prefix drop_cat ltnn subnn drop0 fmK.
Qed.

Lemma dvdmm : reflexive dvdm.
Proof. exact: prefix_refl. Qed.

Lemma dvd1m m : dvdm onem m.
Proof. by rewrite /dvdm fm1 prefix0s. Qed.

Lemma dvdm1 m : (dvdm m onem) = (m == onem).
Proof. by rewrite /dvdm -val_eqE/= fm1 prefixs0. Qed.

Lemma dvdm_mulr d m1 m2 : dvdm d m1 -> dvdm d (mulm m1 m2).
Proof. by rewrite /dvdm fmM; apply: prefix_catl. Qed.

Lemma mulKm m1 m2 : divm (mulm m1 m2) m1 = m2.
Proof.
by rewrite /divm /dvdm fmM prefix_prefix drop_cat ltnn subnn drop0 fmK.
Qed.

Lemma divKm m1 m2 : dvdm m1 m2 -> mulm m1 (divm m2 m1) = m2.
Proof.
move=> /dvdmP[{}m2 <-].
by rewrite /divm /dvdm fmM prefix_prefix drop_cat ltnn subnn drop0 fmK.
Qed.

Section MalgNmod.

Context {G : nmodType} (m : fmonom I).

Implicit Types (g : {malg G[fmonom I]}).

(* left Euclidean division of polynomial by monomial *)
Definition divfgm g :=
  \sum_(k <- msupp g | dvdm m k) << g@_k *g divm k m >>.

Definition modfgm g := \sum_(k <- msupp g | ~~ dvdm m k) << g@_k *g k >>.

Lemma divfgmEw g domg : (msupp g `<=` domg)%fset ->
  divfgm g = \sum_(k <- domg | dvdm m k) << g@_k *g divm k m >>.
Proof.
move=> le_d; rewrite [LHS]big_mkcond [RHS]big_mkcond (big_fset_incl _ le_d)//.
by move=> k _; case: msuppP => // _ _; rewrite monalgU0 if_same.
Qed.

Lemma modfgmEw g domg : (msupp g `<=` domg)%fset ->
  modfgm g = \sum_(k <- domg | ~~ dvdm m k) << g@_k *g k >>.
Proof.
move=> le_d; rewrite [LHS]big_mkcond [RHS]big_mkcond (big_fset_incl _ le_d)//.
by move=> k _; case: msuppP => // _ _; rewrite monalgU0 if_same.
Qed.

Fact divfgm_is_nmod_morphism : nmod_morphism divfgm.
Proof.
split=> [|g1 g2]; first by rewrite /divfgm msupp0 big_mkcond big_seq_fset0.
rewrite (divfgmEw (msuppD_le _ _)) (divfgmEw (fsubsetUl _ (msupp g2))).
rewrite (divfgmEw (fsubsetUr (msupp g1) _)) -big_split/=.
by apply/eq_bigr => k; rewrite mcoeffD monalgUD.
Qed.

Fact modfgm_is_nmod_morphism : nmod_morphism modfgm.
Proof.
split=> [|g1 g2]; first by rewrite /modfgm msupp0 big_mkcond big_seq_fset0.
rewrite (modfgmEw (msuppD_le _ _)) (modfgmEw (fsubsetUl _ (msupp g2))).
rewrite (modfgmEw (fsubsetUr (msupp g1) _)) -big_split/=.
by apply/eq_bigr => k; rewrite mcoeffD monalgUD.
Qed.

HB.instance Definition _ :=
  GRing.isNmodMorphism.Build {malg G[fmonom I]} {malg G[fmonom I]} divfgm
    divfgm_is_nmod_morphism.

HB.instance Definition _ :=
  GRing.isNmodMorphism.Build {malg G[fmonom I]} {malg G[fmonom I]} modfgm
    modfgm_is_nmod_morphism.

Lemma divfgmU x k :
  divfgm << x *g k >> = if dvdm m k then << x *g divm k m >> else 0.
Proof. by rewrite (divfgmEw msuppU_le) big_mkcond big_seq_fset1 mcoeffUU. Qed.

Lemma modfgmU x k : modfgm << x *g k >> = if dvdm m k then 0 else << x *g k >>.
Proof.
by rewrite (modfgmEw msuppU_le) big_mkcond big_seq_fset1 mcoeffUU if_neg.
Qed.

Lemma modfgm_id g : {in msupp g, forall k, ~~ dvdm m k} -> modfgm g = g.
Proof.
move=> Hsupp; rewrite [LHS]big_mkcond/= [RHS]monalgE.
by apply/eq_big_seq => k kg; rewrite (Hsupp _ kg).
Qed.

End MalgNmod.

Lemma mcoeff_div (G : nmodType) (m1 m2 : fmonom I) (g : {malg G[fmonom I]}) :
  (divfgm m1 g)@_m2 = g@_(mulm m1 m2).
Proof.
rewrite raddf_sum/=; have [m_in_g|m_nin_g] := msuppP g; last first.
  apply/big1_seq => /= _ /andP[/dvdmP[m <-]] m_in_g; rewrite mcoeffU mulKm.
  by case: eqP m_in_g m_nin_g => // <- ->.
rewrite big_mkcond/= (big_fsetD1 _ m_in_g)/= dvdm_mulr ?dvdmm// mulKm.
rewrite mcoeffUU big1_fset ?addr0// => /= m /[!inE] /andP[+ _] _.
case dvdmP => // -[{}m <-]; rewrite mulKm mcoeffU.
by have [->|//] := m =P _; rewrite eqxx.
Qed.

Lemma mcoeff_mod (G : nmodType) (m1 m2 : fmonom I) (g : {malg G[fmonom I]}) :
  (modfgm m1 g)@_m2 = if dvdm m1 m2 then 0 else g@_m2.
Proof.
rewrite raddf_sum/= big_fset_condE/=.
set supp := imfset _ _ _; case: (boolP (m2 \in supp)).
  move=> /[dup] /big_fsetD1->/=; rewrite !inE/= => /andP[_ ?]; rewrite ifN//.
  rewrite mcoeffUU big1_fset ?addr0//= => i.
  by rewrite !inE => /and3P[ik _ _] _; rewrite mcoeffU (negbTE ik).
rewrite inE negb_and negbK => hk; set rhs := RHS.
have {rhs}->: rhs = 0.
  by rewrite /rhs; case/orP: hk => [kg|->]//; rewrite mcoeff_outdom// if_same.
rewrite big1_fset//= => i /[!inE] /andP[ig mi] _.
by rewrite mcoeffU; case: eqP hk mi => //<- /[!ig]/= ->.
Qed.

Lemma divfgMm (G : nmodType) (m1 m2 : fmonom I) (g : {malg G[fmonom I]}) :
  divfgm (mulm m1 m2) g = divfgm m2 (divfgm m1 g).
Proof. by apply/malgP => /= m; rewrite !mcoeff_div mulmA. Qed.

Section MalgSemiRing.

Context {R : pzSemiRingType}.

Implicit Types (g : {malg R[fmonom I]}).

Lemma mulKfgm m g : divfgm m (<< m >> * g) = g.
Proof.
rewrite mulUfg raddf_sum/= [RHS]monalgE; apply/eq_bigr => k _.
by rewrite mul1r divfgmU dvdm_mulr ?dvdmm// mulKm.
Qed.

Lemma modfgmMr m g : modfgm m (<< m >> * g) = 0.
Proof.
rewrite mulUfg raddf_sum/=; apply/big1_fset => /= k kg _.
by rewrite mul1r modfgmU dvdm_mulr ?dvdmm.
Qed.

Lemma divfgm_eq m g : g = << m >> * divfgm m g + modfgm m g.
Proof.
rewrite /divfgm /modfgm mulr_sumr big_mkcond [r in _ + r]big_mkcond.
rewrite -big_split/= [LHS]monalgE; apply/eq_bigr=> k _.
by case: ifP; rewrite (addr0, add0r)// mulfgUU mul1r => /divKm->.
Qed.

End MalgSemiRing.

End NCMonalg.
End NCMonalg.

(*************************************)
(* Commutative monomials/polynomials *)
(*************************************)
Module CMonalg.

Abbreviation divm := divcm.

Section CMonalg.

Context {I : choiceType}.

Implicit Types (m : cmonom I).

Definition dvdm m1 m2 : bool := all (fun i => m1 i <= m2 i) (finsupp m1).

Lemma dvdmPleq {m1 m2} : reflect (forall i, m1 i <= m2 i) (dvdm m1 m2).
Proof.
apply/(iffP idP) => [dvd i|?]; last exact/allP.
by case: finsuppP (allP dvd i) => // _ ->.
Qed.

Lemma dvdmE m1 m2 : dvdm m1 m2 = (mulm (divm m2 m1) m1 == m2).
Proof.
apply/dvdmPleq/cmP => [+ i|+ i] => /(_ i); rewrite cmM divcmE.
  exact/subnK.
apply/contra_eqT; rewrite -ltnNge => /[dup] /ltnW /eqP ->.
by rewrite add0n ltn_neqAle eq_sym => /andP[].
Qed.

Lemma dvdmP {m1 m2} : reflect (exists m, mulm m1 m = m2) (dvdm m1 m2).
Proof.
apply/(iffP idP).
  by rewrite dvdmE => /eqP<-; exists (divm m2 m1); rewrite mulmC.
by move=> [m <-]; apply/dvdmPleq => i; rewrite cmM leq_addr.
Qed.

Lemma dvdmm : reflexive dvdm.
Proof. by move=> m; apply/dvdmPleq. Qed.

Lemma dvd1m m : dvdm onem m.
Proof. by apply/dvdmP; exists m; rewrite mul1m. Qed.

Lemma dvdm1 m : (dvdm m onem) = (m == onem).
Proof.
apply/idP/eqP => [dvd|->]; last exact/dvdmm.
by apply/eqP/cmP => i; move: (dvdmPleq dvd i); rewrite cm1 leqn0 => /eqP.
Qed.

Lemma dvdm_mull d m1 m2 : dvdm d m2 -> dvdm d (mulm m1 m2).
Proof.
move=> dvd; apply/dvdmPleq => i.
by apply/(leq_trans (dvdmPleq dvd i)); rewrite cmM leq_addl.
Qed.

Lemma dvdm_mulr d m1 m2 : dvdm d m1 -> dvdm d (mulm m1 m2).
Proof. by rewrite mulmC; apply/dvdm_mull. Qed.

Lemma divKm m1 m2 : dvdm m1 m2 -> mulm m1 (divm m2 m1) = m2.
Proof. by move=> /dvdmP[{}m2 <-]; rewrite mulKcm. Qed.

Lemma divmK m1 m2 : dvdm m1 m2 -> mulm (divm m2 m1) m1 = m2.
Proof. by move=> /divKm; rewrite mulmC. Qed.

Section MalgNmod.

Context {G : nmodType} (m : cmonom I).

Implicit Types (g : {malg G[cmonom I]}).

(* Euclidean division of polynomial by monomial *)
Definition divfgm g :=
  \sum_(k <- msupp g | dvdm m k) << g@_k *g divm k m >>.

Definition modfgm g := \sum_(k <- msupp g | ~~ dvdm m k) << g@_k *g k >>.

Lemma divfgmEw g domg : (msupp g `<=` domg)%fset ->
  divfgm g = \sum_(k <- domg | dvdm m k) << g@_k *g divm k m >>.
Proof.
move=> le_d; rewrite [LHS]big_mkcond [RHS]big_mkcond (big_fset_incl _ le_d)//.
by move=> k _; case: msuppP => // _ _; rewrite monalgU0 if_same.
Qed.

Lemma modfgmEw g domg : (msupp g `<=` domg)%fset ->
  modfgm g = \sum_(k <- domg | ~~ dvdm m k) << g@_k *g k >>.
Proof.
move=> le_d; rewrite [LHS]big_mkcond [RHS]big_mkcond (big_fset_incl _ le_d)//.
by move=> k _; case: msuppP => // _ _; rewrite monalgU0 if_same.
Qed.

Fact divfgm_is_nmod_morphism : nmod_morphism divfgm.
Proof.
split=> [|g1 g2]; first by rewrite /divfgm msupp0 big_mkcond big_seq_fset0.
rewrite (divfgmEw (msuppD_le _ _)) (divfgmEw (fsubsetUl _ (msupp g2))).
rewrite (divfgmEw (fsubsetUr (msupp g1) _)) -big_split/=.
by apply/eq_bigr => k; rewrite mcoeffD monalgUD.
Qed.

Fact modfgm_is_nmod_morphism : nmod_morphism modfgm.
Proof.
split=> [|g1 g2]; first by rewrite /modfgm msupp0 big_mkcond big_seq_fset0.
rewrite (modfgmEw (msuppD_le _ _)) (modfgmEw (fsubsetUl _ (msupp g2))).
rewrite (modfgmEw (fsubsetUr (msupp g1) _)) -big_split/=.
by apply/eq_bigr => k; rewrite mcoeffD monalgUD.
Qed.

HB.instance Definition _ :=
  GRing.isNmodMorphism.Build {malg G[cmonom I]} {malg G[cmonom I]} divfgm
    divfgm_is_nmod_morphism.

HB.instance Definition _ :=
  GRing.isNmodMorphism.Build {malg G[cmonom I]} {malg G[cmonom I]} modfgm
    modfgm_is_nmod_morphism.

Lemma divfgmU x k :
  divfgm << x *g k >> = if dvdm m k then << x *g divm k m >> else 0.
Proof. by rewrite (divfgmEw msuppU_le) big_mkcond big_seq_fset1 mcoeffUU. Qed.

Lemma modfgmU x k : modfgm << x *g k >> = if dvdm m k then 0 else << x *g k >>.
Proof.
by rewrite (modfgmEw msuppU_le) big_mkcond big_seq_fset1 mcoeffUU if_neg.
Qed.

End MalgNmod.

Lemma mcoeff_div (G : nmodType) (m1 m2 : cmonom I) (g : {malg G[cmonom I]}) :
  (divfgm m1 g)@_m2 = g@_(mulm m1 m2).
Proof.
rewrite raddf_sum/=; have [m_in_g|m_nin_g] := msuppP g; last first.
  apply/big1_seq => /= _ /andP[/dvdmP[m <-]] m_in_g; rewrite mcoeffU mulKcm.
  by case: eqP m_in_g m_nin_g => // <- ->.
rewrite big_mkcond/= (big_fsetD1 _ m_in_g)/= dvdm_mulr ?dvdmm// mulKcm.
rewrite mcoeffUU big1_fset ?addr0// => /= m /[!inE] /andP[+ _] _.
case dvdmP => // -[{}m <-]; rewrite mulKcm mcoeffU.
by have [->|//] := m =P _; rewrite eqxx.
Qed.

Lemma divfgMm (G : nmodType) (m1 m2 : cmonom I) (g : {malg G[cmonom I]}) :
  divfgm (mulm m1 m2) g = divfgm m2 (divfgm m1 g).
Proof. by apply/malgP => /= m; rewrite !mcoeff_div mulmA. Qed.

Section MalgSemiRing.

Context {R : pzSemiRingType}.

Implicit Types (g : {malg R[cmonom I]}).

Lemma mulKfgm m g : divfgm m (<< m >> * g) = g.
Proof.
rewrite mulUfg raddf_sum/= [RHS]monalgE; apply/eq_bigr => k _.
by rewrite mul1r divfgmU dvdm_mulr ?dvdmm// mulKcm.
Qed.

Lemma mulfgmK m g : divfgm m (g * << m >>) = g.
Proof. by rewrite commU mulKfgm. Qed.

Lemma modfgmMr m g : modfgm m (<< m >> * g) = 0.
Proof.
rewrite mulUfg raddf_sum/=; apply/big1_fset => /= k kg _.
by rewrite mul1r modfgmU dvdm_mulr ?dvdmm.
Qed.

Lemma modfgmMl m g : modfgm m (g * << m >>) = 0.
Proof. by rewrite commU modfgmMr. Qed.

Lemma divfgm_eq m g : g = << m >> * divfgm m g + modfgm m g.
Proof.
rewrite /divfgm /modfgm mulr_sumr big_mkcond [r in _ + r]big_mkcond.
rewrite -big_split/= [LHS]monalgE; apply/eq_bigr=> k _.
by case: ifP; rewrite (addr0, add0r)// mulfgUU mul1r => /divKm->.
Qed.

End MalgSemiRing.

End CMonalg.
End CMonalg.
