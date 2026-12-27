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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge .
From Huma Require Import HumaDutStqFastTypeQBFree HumaDutStqFastTypeQBGrantTree HumaDutStqFastTypeQBGrantPins.
From Huma Require Import HumaDutStqFastTypeQBSlots HumaDutWbRobMask HumaDutRobDoneTally HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStqFastTypeQBRankPins HumaDutNpcNextCond.
From Huma Require Import HumaDutStqFastTypeQBRank HumaDutStqFastTypeQBFire.
From Huma Require Import HumaDutStqFastTypeQBSelection HumaDutPtwNextOneHot.
From Huma Require Import HumaDutStqFastTypeQBOne HumaDutStqFastTypeQBUnion HumaDutReclaim.
From Huma Require Import HumaDutStqFastTypeQBEncode .
From Huma Require Import HumaDutStqFastTypeQBCodePins .
From Huma Require Import HumaDutStqFastTypeQBCode .
Module StqFastTypeQBTagPort.
Import StqFastTypeQBCodePins StqFastTypeQBCode.
Definition dport i:=nth i [(ReadZero.L 256301 863 219);(ReadZero.L 256330 863 248);(ReadZero.L 256359 863 277);(ReadZero.L 256388 863 306);(ReadZero.L 256417 863 335);(ReadZero.L 256446 863 364);(ReadZero.L 256475 863 393);(ReadZero.L 256504 863 422)] (ReadZero.L 0 0 0).
Definition rport i:=nth i [(ReadZero.L 235499 848 858);(ReadZero.L 235534 848 893);(ReadZero.L 235569 848 928);(ReadZero.L 235604 848 963);(ReadZero.L 235639 848 998);(ReadZero.L 235674 848 1033);(ReadZero.L 235709 848 1068);(ReadZero.L 235744 848 1103)] (ReadZero.L 0 0 0).
Definition pos i:=1305-Z.of_nat i*178.
Definition wiring i:=
 let r:=rename_stage i in let d:=decode_stage i in
 seek (fresh r) 53 5=Some (id (dport i),0) /\
 seek (stale r) 53 5=Some (id (rport i),0) /\
 seek (fresh d) 59 5=Some (id (encoded i),0) /\
 seek (stale d) 59 5=Some (id (dport i),0) /\
 seek bus (pos i) 5=Some (output_key i,59) /\
 atwidth (encoded i) 5 /\ atwidth (dport i) 5 /\ atwidth (rport i) 5 /\
 d_ff i 5 (id (dport i)) (pos i) /\ MatchPipeEdge.r_ff 5 (id (rport i)) i 53.
Lemma pins i : (i<8)%nat -> wiring i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma field d st w a b ctl s o x y :
 observed d st -> 0<w -> 0<=o -> o+5<=w ->
 PhysicalGuard.read d st ctl (flag st ctl) -> correct w a b ctl s ->
 seek (fresh s) o 5=Some (id x,0) -> seek (stale s) o 5=Some (id y,0) ->
 atwidth x 5 -> atwidth y 5 ->
 cut (word st (id (dest s))) o 5 = if flag st ctl then word st (id x) else word st (id y).
Proof.
 intros H W O J G [[A [B [C [F K]]]] [T U]] R S P Q.
 pose proof (evaluate _ _ _ H T) as X. rewrite B in X.
 pose proof (evaluate _ _ _ H U) as Y. rewrite C in Y.
 pose proof (MatchFtqBus.same _ _ _ _ _
    (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ A W G X Y)) as E.
 rewrite E. destruct (flag st ctl).
 - rewrite (extract st _ o 5 _ _ T O ltac:(lia) ltac:(lia) R).
   unfold cut. rewrite (StqWrite.cut_zero _ 5 ltac:(lia)). exact (Z.mod_small _ _ (proj1 (PhysicalPc.get d st H _ _ _ _ P))).
 - rewrite (extract st _ o 5 _ _ U O ltac:(lia) ltac:(lia) S).
   unfold cut. rewrite (StqWrite.cut_zero _ 5 ltac:(lia)). exact (Z.mod_small _ _ (proj1 (PhysicalPc.get d st H _ _ _ _ Q))).
Qed.
Lemma decode d st i : observed d st -> (i<8)%nat ->
 cut (word st (output_key i)) 59 5 = if take_decode st then id_at st i else word st (id (dport i)).
Proof.
 intros H I. destruct (pins _ I) as (_&_&X&Y&_&A&B&_).
 pose proof (proj1 (Forall_forall _ _) MatchDecode.certified_all _ (@nth_In MatchPipe.stage i MatchDecode.stages MatchDecode.s0 I)) as V.
 exact (field d st 178 146 122 177216 _ 59 _ _ H ltac:(lia) ltac:(lia) ltac:(lia)
  (LoadLogic.tap_bit d st H 177216 538 121 ltac:(vm_compute;auto)) V X Y A B).
Qed.
Lemma rename d st i : observed d st -> (i<8)%nat ->
 cut (word st (id (dest (rename_stage i)))) 53 5 =
 if take_rename st then word st (id (dport i)) else word st (id (rport i)).
Proof.
 intros H I. destruct (pins _ I) as (X&Y&_&_&_&_&A&B&_).
 pose proof (proj1 (Forall_forall _ _) MatchRename.certified_all _ (@nth_In MatchPipe.stage i MatchRename.stages MatchRename.s0 I)) as V.
 exact (field d st 212 180 118 223849 _ 53 _ _ H ltac:(lia) ltac:(lia) ltac:(lia)
  (LoadLogic.tap_bit d st H 223849 453 15 ltac:(vm_compute;auto)) V X Y A B).
Qed.
End StqFastTypeQBTagPort.
