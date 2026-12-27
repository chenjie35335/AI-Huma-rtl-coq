From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextPacked HumaDutPtwNextSelectCheck
  HumaDutWalkNextBarePhase HumaDutWalkNextBareIdle HumaDutPtwNextLookupRecords.
Module PtwPpn.
Import StqWrite ArbBus PtwPacked PtwThreshold.
Lemma equal x y w : 0<=w -> 0<=x<2^w -> 0<=y<2^w ->
  (forall i,0<=i<w -> cut x i 1=cut y i 1) -> x=y.
Proof.
  intros R X Y F. apply Z.bits_inj'. intros i I. destruct (Z.lt_ge_cases i w) as [N|N].
  - rewrite <- !Reclaim.extract by lia. unfold cut in F. rewrite F by lia. reflexivity.
  - rewrite <- (Z.mod_small x _ X),<- (Z.mod_small y _ Y),!Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma join20 x :
  cut x 0 20 = parts (cut x 10 10) (cut x 0 10) 10 10.
Proof.
  apply (equal _ _ 20 ltac:(lia));[exact (bitSlice_bounds 0 20 _)|exact (ArbBus.range _ _ 10 10 ltac:(lia) ltac:(lia))|].
  intros i N. destruct (Z.lt_ge_cases i 10);
    rewrite cut_split by lia;destruct (i <? 10) eqn:D;
    [|apply Z.ltb_ge in D;lia|apply Z.ltb_lt in D;lia|];rewrite !WalkPhase.nested by lia;
    f_equal;lia.
Qed.
Lemma halves x o : 0<=o ->
  cut x o 20=parts (cut x (o+10) 10) (cut x o 10) 10 10.
Proof.
  intro N. pose proof (join20 (cut x o 20)) as A. rewrite !WalkPhase.nested,Z.add_0_r in A by lia.
  exact A.
Qed.
Definition page st:=cut (payload st) 8 20.
Definition compose p (l:bool) a :=
  if l then parts (cut p 10 10) (cut a 12 10) 10 10 else p.
Section Run.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st) (V:PtwSelect.valid st).
Lemma lower :
  cut (val st packet) 12 10 =
   if level st then cut (word st 158937) 0 10 else cut (payload st) 8 10.
Proof.
  apply (equal _ _ 10 ltac:(lia));[exact (bitSlice_bounds 12 22 _)|destruct (level st);
    [exact (bitSlice_bounds 0 10 _)|exact (bitSlice_bounds 8 18 _)]|].
  intros i N. set (n:=Z.to_nat i).
  assert (B:(n<10)%nat) by (unfold n;lia).
  assert (E:i=Z.of_nat n) by (unfold n;lia). rewrite E.
  rewrite WalkPhase.nested by lia.
  pose proof (ArbBus.slice d st packet (12+Z.of_nat n) 1 (Some (line n)) H (proj1 PtwPacked.cert) ltac:(lia) ltac:(lia)
    ltac:(change (12+Z.of_nat n+1<=32);lia) (position n B)) as X.
  change (cut (val st packet) (12+Z.of_nat n) 1 = word st (PtwSelect.out (PtwSelect.lane n))) in X.
  rewrite X,(PtwSelect.selected_bit _ _ _ H U V B (PtwSelectCheck.check _ B)).
  unfold PtwSelect.low. destruct (level st);rewrite WalkPhase.nested by lia;reflexivity.
Qed.
Theorem formula : bitSlice (word st 329866) 12 32 = compose (page st) (level st) (WalkIdle.req st).
Proof.
  pose proof (ArbBus.slice d st packet 22 10 (Some high) H (proj1 PtwPacked.cert) ltac:(lia) ltac:(lia)
    ltac:(change (22+10<=32);lia) ltac:(reflexivity)) as X.
  change (cut (val st packet) 22 10=cut (payload st) 18 10) in X.
  change (cut (word st 329866) 12 20 = compose (page st) (level st) (WalkIdle.req st)).
  rewrite (output_word _ _ H U V), (halves _ 12 ltac:(lia)).
  change (parts (cut (val st packet) 22 10) (cut (val st packet) 12 10) 10 10 =
    compose (page st) (level st) (WalkIdle.req st)).
  rewrite X,lower. unfold compose,page. destruct (level st).
  - pose proof (PtwLookupRecords.tag _ _ H) as Y.
    change (word st 158937=cut (WalkIdle.req st) 12 20) in Y.
    rewrite Y,!WalkPhase.nested by lia. reflexivity.
  - symmetry. exact (halves _ 8 ltac:(lia)).
Qed.
End Run.
End PtwPpn.
