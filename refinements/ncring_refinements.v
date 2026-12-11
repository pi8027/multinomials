From HB Require Import structures.
From Stdlib Require Import BinPos BinNat BinInt.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice.
From mathcomp Require Import bigop nmodule rings_modules_and_algebras.
From mathcomp Require Import finmap monalg.
From mathcomp Require Import zify.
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
Proof. case: P => //= i n P Q leb /and4P[+ -> -> ->]/=; lia. Qed.

Lemma is_normW b P : is_norm_rec b P -> is_norm P.
Proof. exact/is_norm_recW/Pos_leb_1_l. Qed.

Context (oneCneq0 : ~~ eqbC oneC zeroC).
Context (opp_eq0 : forall c, is_normC c -> eqbC (oppC c) zeroC = eqbC c zeroC).
Context (is_normC_0 : is_normC zeroC).
Context (is_normC_1 : is_normC oneC).
Context (is_normC_N : {in is_normC, forall c, is_normC (oppC c)}).
Context (is_normC_D : {in is_normC &, forall c c', is_normC (addC c c')}).
Context (is_normC_M : {in is_normC &, forall c c', is_normC (mulC c c')}).

Lemma norm_mkXi i : is_norm_rec i (mkXi i).
Proof. by rewrite /is_norm/= Pos.leb_refl oneCneq0 is_normC_1 is_normC_0. Qed.

Lemma norm_mkPX i n P Q :
  is_norm P -> is_norm_rec (Pos.succ i) Q -> is_norm_rec i (mkPX i n P Q).
Proof.
rewrite /is_norm; case: P => [c/=|j m Pl Pr/= /and4P[_]].
  by case: ifP => [_ _|/= -> /= -> ->]; first apply: is_norm_recW; lia.
case: ifPn => /=[/andP[/Pos.eqb_spec<- _] -> -> + ->|+ -> -> -> ->].
  by rewrite Pos.leb_refl.
by rewrite Pos.leb_refl/= Pos_leb_1_l !andbT; case: Pr.
Qed.

Lemma norm_oppP P : is_norm P -> is_norm (oppP P).
Proof.
rewrite /is_norm; elim: P xH => [c _ /is_normC_N|]//=.
move=> i j P IHP Q IHQ b /and4P[-> + HP {b j Q}/IHQ->]; rewrite {}IHP//= andbT.
by case: P HP => /=[c /opp_eq0->|j m Pl [c/= /and4P[_ _ _ /opp_eq0->]|]].
Qed.

Lemma norm_addCP b c P :
  is_normC c -> is_norm_rec b P -> is_norm_rec b (addCP c P).
Proof.
elim: P b => [c'|i n P _ Q IHQ] b/=; first exact: is_normC_D.
by move=> + /and4P[-> -> ->/=]; apply: IHQ.
Qed.

Lemma norm_addPX b P i n Q :
  Pos.leb b i -> (forall Q, is_norm Q -> is_norm (addP P Q)) ->
  is_norm P -> is_norm_rec b Q -> is_norm_rec b (addPX addP P i n Q).
Proof.
rewrite /is_norm => + IHP HP.
elim: Q b n => [c|j m Ql IHQl Qr IHQr]/= b n bi.
  by move=> Hc; apply/is_norm_recW/norm_mkPX.
move=> /and4P[bj HQlaux HQl HQr].
have [ltji|ltij|eqij] := Pos_compareP.
- apply/is_norm_recW/norm_mkPX => //; apply/IHQr/HQr; lia.
- by apply/is_norm_recW/norm_mkPX => //=; rewrite HQlaux HQl HQr/= andbT; lia.
have [mn|k mE|k nE] := Z_pos_subP.
- apply/is_norm_recW/norm_mkPX => //; first exact/IHP/HQl.
  by rewrite eqij.
- apply/is_norm_recW/norm_mkPX => //; last by rewrite eqij.
  by apply/IHP/is_norm_recW/norm_mkPX; rewrite // Pos_leb_1_l.
- by apply/is_norm_recW/norm_mkPX => //; apply/IHQl/HQl/Pos_leb_1_l.
Qed.

Lemma norm_addP P Q : is_norm P -> is_norm Q -> is_norm (addP P Q).
Proof.
rewrite /is_norm; elim: P Q xH => [c|i n Pl IHPl Pr IHPr].
  by move=> ? ?; apply: norm_addCP.
elim=> [c|j m Ql IHQl Qr IHQr] b/=.
  by move=> /and4P[-> -> ->/=] /[swap]; exact: norm_addCP.
have [ltji|ltij|{j}<-] := Pos_compareP.
- move=> /= HP /and4P[-> -> -> ?]/=.
  by apply/IHQr => //=; case/and4P: HP => /= _ -> -> ->; lia.
- move=> /= /and4P[-> -> -> ?] HQ/=.
  by apply/IHPr => //=; case/and4P: HQ => /= _ -> -> ->; lia.
move=> /and4P[bi HPlaux HPl HPr] /and4P[bj HQlaux HQl HQr].
case: Z_pos_subP => [{m} _|{}m _|k Hk].
- exact/is_norm_recW/norm_mkPX/IHPr/HQr/HPr/IHPl/HQl/HPl.
- apply/is_norm_recW/norm_mkPX/IHPr/HQr/HPr; first exact/bi.
  by apply/IHPl/is_norm_recW/norm_mkPX => //; exact: Pos_leb_1_l.
- apply/is_norm_recW/norm_mkPX/IHPr/HQr/HPr => //.
  apply/norm_addPX/HQl/HPl; first exact/Pos_leb_1_l.
  by move=> Q; exact/IHPl/HPl.
Qed.

Lemma norm_mulCP c P : is_normC c -> is_norm P -> is_norm (mulCP c P).
Proof.
rewrite /mulCP; case: ifP => // _; case: ifP => // _.
rewrite /is_norm => Hc; elim: P xH => [c'|i n Pl IHPl Pr IHPr]/= b.
  exact: is_normC_M.
move=> /and4P[bi HPlaux HPl HPr].
exact/is_norm_recW/norm_mkPX/IHPr/HPr/IHPl/is_normW/HPl.
Qed.

Lemma norm_mulP P Q : is_norm P -> is_norm Q -> is_norm (mulP P Q).
Proof.
move=> + HQ; elim: P => [c|i n Pl IHPl Pr IHPr]/=.
  by move=> ?; apply/norm_mulCP.
rewrite /is_norm/= => /and4P[bi HPlaux HPl HPr].
apply/norm_addPX/IHPr/is_normW/HPr => //; last exact/IHPl/HPl.
by move=> ? ?; apply/norm_addP; first apply/IHPl.
Qed.

Lemma norm_powPpos P Q p : is_norm P -> is_norm Q -> is_norm (powPpos P Q p).
Proof.
elim: p P Q => [p IHp|p IHp|] P Q HP HQ/=; last exact/norm_mulP.
  exact/norm_mulP/HQ/IHp/HQ/IHp/HQ/HP.
exact/IHp/HQ/IHp/HQ/HP.
Qed.

Lemma norm_powPN P n : is_norm P -> is_norm (powPN P n).
Proof. by case: n => //= p HP; apply/norm_powPpos. Qed.

End NormalForm.

End NCPol.
