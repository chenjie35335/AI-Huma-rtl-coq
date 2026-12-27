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
From Huma Require Import HumaDutStqFastTypeQBNowEdge HumaDutReclaim HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutStqFastTypeQBFire .
From Huma Require Import HumaDutStqFastTypeQBUnion HumaDutWbRobMask HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutStqFastTypeQBGrantTree .
From Huma Require Import HumaDutStqFastTypeQBGrantPins HumaDutStqFastTypeQBChronology.
Module StqFastTypeQBSiblings.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBPrefix StqFastTypeQBUnion StqFastTypeQBOrigin.
Definition stall i:=nth i [(ReadZero.L 153889 537 54);(ReadZero.L 154510 577 151);(ReadZero.L 155164 577 154);(ReadZero.L 155838 577 156);(ReadZero.L 156593 577 158);(ReadZero.L 157274 577 160);(ReadZero.L 157999 577 162);(ReadZero.L 158575 577 164)] (ReadZero.L 0 0 0).
Lemma drop_link i : (i<7)%nat ->
 atwidth (stall (S i)) 1 /\ drives (dropped (S i)) 1 (either (op (dropped i)) (op (stall (S i)))).
Proof. intro I. do 7 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Section Logic.
Context {d st} (H:observed d st).
Lemma older i b : (b<=i<8)%nat -> drop st i=false -> drop st b=false.
Proof.
 intros [B I]. induction B as [|i W IH];[auto|].
 destruct (drop_link i ltac:(lia)) as [A M]. destruct (muxes i ltac:(lia)) as [D _].
 pose proof (gate_or _ _ H _ _ _ _ _ _ _ M
  (tap_bit _ _ H _ _ _ D) (tap_bit _ _ H _ _ _ A)) as Y.
 unfold drop. rewrite (ReadRoute.bit_value _ _ _ _ Y),orb_false_iff.
 intros [X _]. exact (IH ltac:(lia) X).
Qed.
Lemma granted i b k : (b<i<8)%nat -> 0<=k<32 ->
 accepted st i -> tag st b k=true -> accepted st b.
Proof.
 intros I K (D&F&M&V) T. refine (conj D (conj F (conj M _))).
 pose proof (older i b ltac:(lia) (available H i ltac:(lia) V)) as Z0.
 pose proof (StqFastTypeQBGrantPins.accepted d st b k H ltac:(lia) K T) as E.
 destruct (StqFastTypeQBPack.links b ltac:(lia)) as [A [P Q]].
 destruct (muxes b ltac:(lia)) as [C _].
 pose proof (LoadLogic.gate_neg _ _ H _ _ _ _ _ P (tap_bit _ _ H _ _ _ C)) as U.
 pose proof (LoadLogic.gate_and _ _ H _ _ _ _ _ _ _ Q (tap_bit _ _ H _ _ _ A) U) as L.
 unfold lane. unfold drop in Z0. rewrite (ReadRoute.bit_value _ _ _ _ L),E,Z0. reflexivity.
Qed.
End Logic.
Lemma installed start env s t i k : DutTrace.legal start env s (S t) -> (i<8)%nat -> 0<=k<32 ->
 powered (env t)=true -> accepted (fst (s t)) i -> StqFastTypeQBClear.cleared (fst (s t)) k=false ->
 StqFastTypeQBChronology.born s t i k -> StqFastTypeQBPrefix.now (fst (s (S t))) k=true.
Proof.
 intros L I K P A C B. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct A as (D&F&M&V). rewrite (StqFastTypeQBNowEdge.edge _ _ _ _ _ L K),P.
 unfold StqFastTypeQBNowEdge.update. rewrite F,M,C,andb_false_r,orb_true_iff.
 destruct B as [R|[b [B T]]].
 - left. now rewrite R.
 - right. apply (proj2 (complete H _ K)). exists b. split;[lia|].
   exact (conj (granted H i b k ltac:(lia) K (conj D (conj F (conj M V))) T) T).
Qed.
End StqFastTypeQBSiblings.
