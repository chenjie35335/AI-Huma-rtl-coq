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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataPrf HumaDutStqDataSelect HumaDutReadZero
  HumaDutArb HumaDutArbGate HumaDutArbMerge HumaDutArbMarks HumaDutArbEnable.
Import ReadZero Arb StqDataSelect.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath ArbMarks.
From Huma Require Import HumaDutStqDataStage HumaDutStqDataSource HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataIssue
 HumaDutStqDataLive HumaDutStqDataProducer HumaDutStqDataResolve HumaDutArbReplay.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutArbHistory HumaDutPrf HumaDutPrfBank HumaDutStqDataWitness.
From Huma Require Import HumaDutArbInteger HumaDutArbResults HumaDutArbExec HumaDutArbIssue
  HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobExclusive HumaDutWbRobReply
  HumaDutStqDataTag HumaDutStqDataMatchTag HumaDutStqDataVersion.
Import LoadLogic.
From Huma Require Import HumaDutStqFastGate HumaDutStqFastDiv HumaDutExMulResult
 HumaDutExAluPath0 HumaDutExAluPath1 HumaDutExAluPath2 HumaDutExAluPath3 HumaDutExAluPath4 HumaDutExAluPath5.
From Huma Require Import HumaDutStqFastPath HumaDutStqFastTypeQBFwdSurvive HumaDutStqFastTypeQBFwdNext HumaDutExMulWinner HumaDutExMulMask HumaDutStatusBits HumaDutExDiv HumaDutExDivBus HumaDutExDivWin HumaDutPc HumaDutCsrIrq.
Module StqFastTypeQBFwdM.
Import StqFastGate.

Import ExMulWinner ExMulMask StatusBits ExMulResult StqFastTypeQBFwdSurvive StqFastTypeQBFwdNext.
Lemma low x y a b c : 0<=c<2^32 -> field (packet79 x y a b c) 0 32=c.
Proof.
 intro C. unfold packet79. apply field_ext;try lia;intros i I;repeat step_bit;f_equal;lia.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis F:flag st 89879=false.
Hypothesis R:flag st 236994=true.
Lemma mul0 : flag st 56672=true ->
 Z.land (field (word st 53201) 113 32) (word st 165934)=0.
Proof.
 intro D. pose proof (winner53201 _ _ H D) as X.
 change (word st 53201=packet193 (word st 56672) (word st 56669)) in X.
 rewrite X,(proj2 (proj2 (proj2 (projection _ _)))).
 destruct (flag st 56645) eqn:P.
 - rewrite (winner56669 _ _ H P).
   change (Z.land (field (packet79 (word st 236937) (word st 236936) (word st 236938) (word st 236935) (word st 56650)) 0 32) (word st 165934)=0).
   rewrite (low _ _ _ _ _ (proj1 (PhysicalPc.get _ _ H 56650 32 23 744 ltac:(vm_compute;auto)))).
   exact (safe _ _ _ H valid0 F R P).
 - rewrite (alternate0 _ _ H P). destruct (flag st 56657) eqn:Q;[|reflexivity].
   change (Z.land (field (packet79 (word st 236942) (word st 236941) (word st 236943) (word st 236940) (word st 56661)) 0 32) (word st 165934)=0).
   rewrite (low _ _ _ _ _ (proj1 (PhysicalPc.get _ _ H 56661 32 23 745 ltac:(vm_compute;auto)))).
   exact (safe _ _ _ H valid1 F R Q).
Qed.
Lemma mul2 : flag st 56756=true ->
 Z.land (field (word st 53218) 113 32) (word st 165934)=0.
Proof.
 intro D. pose proof (winner53218 _ _ H D) as X.
 change (word st 53218=packet193 (word st 56756) (word st 56752)) in X.
 rewrite X,(proj2 (proj2 (proj2 (projection _ _)))).
 destruct (flag st 56729) eqn:P.
 - rewrite (winner56752 _ _ H P).
   change (Z.land (field (packet79 (word st 236950) (word st 236949) (word st 236951) (word st 236948) (word st 56733)) 0 32) (word st 165934)=0).
   rewrite (low _ _ _ _ _ (proj1 (PhysicalPc.get _ _ H 56733 32 23 747 ltac:(vm_compute;auto)))).
   exact (safe _ _ _ H valid2 F R P).
 - rewrite (alternate2 _ _ H P). destruct (flag st 56741) eqn:Q;[|reflexivity].
   change (Z.land (field (packet79 (word st 236955) (word st 236954) (word st 236956) (word st 236953) (word st 56745)) 0 32) (word st 165934)=0).
   rewrite (low _ _ _ _ _ (proj1 (PhysicalPc.get _ _ H 56745 32 23 748 ltac:(vm_compute;auto)))).
   exact (safe _ _ _ H valid3 F R Q).
Qed.

Import ExDiv ExDivBus.
Lemma divided c a p w : ExDivBus.wired c p w -> ExDivWin.priority c a ->
 flag st (ReadZero.id (done c))=true -> read_field st w 113 32=word st (ReadZero.id (deps w)).
Proof.
 intros W P C. unfold read_field. rewrite (packed_correct _ _ H _ _ _ _ W P C).
 destruct W as (_ & _ & B & _). unfold frame.
 do 4 (rewrite StqWrite.cut_split by lia; cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont]).
 change (StqWrite.cut (word st (ReadZero.id (deps w))) 0 32 = word st (ReadZero.id (deps w))).
 rewrite StqWrite.cut_zero by lia. apply Z.mod_small. exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ B)).
Qed.
Lemma div0 : flag st 56811=true ->
 Z.land (field (word st 53210) 113 32) (word st 165934)=0.
Proof.
 intro D. pose proof (CsrIrq.land _ _ H 56811 315 301 56809 56810 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 56809 309 12 ltac:(vm_compute;auto)) (tap_bit _ _ H 56810 8 878 ltac:(vm_compute;auto))) as G.
 pose proof D as V. rewrite (ReadRoute.bit_value _ _ _ _ G) in V. apply andb_true_iff in V as [V _].
 change (Z.land (read_field st port0 113 32) (word st 165934)=0).
 rewrite (divided _ _ _ _ ExDivBus.checked0 ExDivWin.checked0 D).
 exact (safe _ _ _ H valid4 F R V).
Qed.
Lemma div1 : flag st 56890=true ->
 Z.land (field (word st 53226) 113 32) (word st 165934)=0.
Proof.
 intro D. pose proof (CsrIrq.land _ _ H 56890 315 304 56888 56889 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 56888 309 13 ltac:(vm_compute;auto)) (tap_bit _ _ H 56889 8 884 ltac:(vm_compute;auto))) as G.
 pose proof D as V. rewrite (ReadRoute.bit_value _ _ _ _ G) in V. apply andb_true_iff in V as [V _].
 change (Z.land (read_field st port1 113 32) (word st 165934)=0).
 rewrite (divided _ _ _ _ ExDivBus.checked1 ExDivWin.checked1 D).
 exact (safe _ _ _ H valid5 F R V).
Qed.
End Circuit.
End StqFastTypeQBFwdM.
