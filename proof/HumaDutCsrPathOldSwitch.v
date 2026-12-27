From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutPc HumaDutStateNextMap.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutStateNextBundlePins.
From Huma Require Import HumaDutSpecMap HumaDutSpecPins HumaDutStateNextBundle HumaDutMoveSample.
From Huma Require Import HumaDutSpecVector.
From Huma Require Import HumaDutSpecSwitch HumaDutStqWrite.
Module CsrPathOldSwitch.
Import StateNextBundlePins SpecPins StateNextRat SpecSwitch.
Lemma high d st : observed d st ->
 exists a,good d st 231 normal a /\ bitSlice a 224 231=word st (id (SpecMap.next_pin 32)).
Proof.
 intro H.
  destruct (SpecVector.grouped_tree d st H 5 0 ltac:(cbn;lia)) as [_ [_ [v [E Bits]]]].
  change (ev d st (tree 5 0) = value 224 v) in E.
  pose proof (PhysicalPc.get d st H _ _ _ _ (positions 32 ltac:(lia))) as [X F].
  pose proof (join_value d st 7 224 (op (SpecMap.next_pin 32)) _ _ _ ltac:(lia) ltac:(lia) F E) as J.
  change (ev d st normal = value 231 (parts (word st (id (SpecMap.next_pin 32))) v 7 224)) in J.
  assert (C : 0<=parts (word st (id (SpecMap.next_pin 32))) v 7 224<2^231).
  { unfold parts. apply HumaStoreChecker.bitwise_bounded with (bits_op:=orb);
       try exact Z.lor_spec;try reflexivity;try lia.
    - rewrite Z.shiftl_mul_pow2 by lia. pose proof (Z.mod_pos_bound (word st (id (SpecMap.next_pin 32))) (2^7) ltac:(lia)). lia.
    - pose proof (Z.mod_pos_bound v (2^224) ltac:(lia)). lia. }
 eexists. split;[exact (conj C J)|].
 change (StqWrite.cut (parts (word st (id (SpecMap.next_pin 32))) v 7 224) 224 7=word st (id (SpecMap.next_pin 32))).
 rewrite StqWrite.cut_split by lia. change (224<?224) with false. cbv beta iota.
 change (224-224) with 0. rewrite StqWrite.cut_zero by lia. exact (Z.mod_small _ _ X).
Qed.
Lemma ordinary d st i:observed d st -> (i<33)%nat ->
 let r:=Z.of_nat i in exists a,good d st 231 normal a /\ bitSlice a (7*r) (7*r+7)=word st (id (SpecMap.next_pin i)).
Proof.
 intros H I r. destruct (Nat.eq_dec i 32) as [->|D];[exact (high _ _ H)|].
 exact (SpecVector.ordinary d st H r _ ltac:(unfold r;lia) (SpecSwitch.index i ltac:(lia))).
Qed.
Theorem select start env s j i:
 DutTrace.legal start env s j -> (i<33)%nat ->
 let st:=fst (s j) in let r:=Z.of_nat i in
 MoveSample.map_at st r=
 if flag st PhysicalGuard.running then
   if flag st 89879 then rename st r else
   if flag st 236994 then restored st r else word st (id (SpecMap.next_pin i))
 else slice reset_map r.
Proof.
 intros L I st r. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
 destruct (B _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
 assert (R : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (A _ _ _ Retire.reset_row) V).
 assert (U : flag st PhysicalGuard.running = b).
 { destruct (Retire.reset_path _ _ b H R) as [_ T]. fold st in T.
   unfold flag,word. rewrite T. destruct b;reflexivity. }
 destruct (B _ _ _ unused) as [u [X Y]].
 assert (G:good d st 231 (node 367542) u) by exact (conj X (eq_trans (A _ _ _ unused) Y)).
 destruct (ordinary d st i H I) as [v [N Tag]].
 destruct (SpecVector.architectural d st H) as [a Arch].
 pose proof (tap_bit d st H 89879 287 110 ltac:(vm_compute;auto)) as F.
 pose proof (tap_bit d st H 236994 849 1022 ltac:(vm_compute;auto)) as P.
 pose proof (good_tap d st H 231 checkpoint ltac:(lia) ltac:(vm_compute;repeat split;discriminate)) as K.
 assert (D:good d st 231 (RV.lit 231 reset_map) reset_map) by (split;[unfold reset_map;lia|reflexivity]).
 pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ restore ltac:(lia) P K N) as W.
 pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ killed ltac:(lia) F G W) as Q.
 pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ flush ltac:(lia) F Arch Q) as T.
 pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ b _ _ reset ltac:(lia) R T D) as M.
 pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ b _ _ circuit ltac:(lia) R Arch D) as C.
 unfold MoveSample.map_at,MoveSample.mapbit,rename,bundle,pick. cbn [offset key].
 rewrite U. unfold word at 1 2.
 rewrite (WbBase.observed_pin _ _ _ _ _ (proj2 M)), (WbBase.observed_pin _ _ _ _ _ (proj2 C)).
 destruct b, (flag st 89879), (flag st 236994);try reflexivity. exact Tag.
Qed.
End CsrPathOldSwitch.
