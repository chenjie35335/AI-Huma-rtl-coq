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
From Huma Require Import HumaDutExDiv HumaDutExDivSign HumaDutExDivWin HumaDutExDivBus HumaDutExDivRoute.
Module StqFastDiv.
Import ExDiv ExDivSign ExDivWin ExDivBus.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma divide c a p w index k :
  wired c p w -> priority c a -> ExDivRoute.connected a w index k ->
  sel st (done c)=true ->
  word st k = word st (ReadZero.id (result p)) /\
  StqWrite.cut (word st (ReadZero.id (packed w))) 146 7 = word st (ReadZero.id (dest p)).
Proof.
  intros W P (l & r & J & L & K & T & N & S & R) C.
  pose proof (packed_correct _ _ H _ _ _ _ W P C) as Y.
  split.
  - rewrite <- K,(ArbExec.path d st l r H L),(ArbInteger.selected d st H r).
    unfold ArbInteger.result,ArbInteger.select. rewrite N.
    cbn [existsb] in S. rewrite !orb_false_r in S.
    change (pick st 32 (ExDivRoute.port_field w 160)) with
      (StqWrite.cut (word st (ReadZero.id (packed w))) 160 32).
    assert (Q:StqWrite.cut (word st (ReadZero.id (packed w))) 160 32 = word st (ReadZero.id (result p))).
    { rewrite Y. exact (upper_field _ _ H c p w 15 32 (direct (result p) 32)
        W ltac:(lia) ltac:(lia) ltac:(lia) eq_refl). }
    apply orb_true_iff in S as [S|S];apply Z.eqb_eq in S;rewrite S;exact Q.
  - rewrite Y. exact (upper_field _ _ H c p w 1 7 (direct (dest p) 7)
      W ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
Qed.
Lemma div0 : flag st 56811=true ->
  word st 53440=word st 56877 /\ StqWrite.cut (word st 53210) 146 7=word st 236907.
Proof.
  exact (divide _ _ _ _ _ _ ExDivBus.checked0 ExDivWin.checked0 ExDivRoute.checked0).
Qed.
Lemma div1 : flag st 56890=true ->
  word st 53447=word st 56956 /\ StqWrite.cut (word st 53226) 146 7=word st 236920.
Proof.
  exact (divide _ _ _ _ _ _ ExDivBus.checked1 ExDivWin.checked1 ExDivRoute.checked1).
Qed.
End Circuit.
End StqFastDiv.
