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
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextControl HumaDutPtwNextTags HumaDutPtwNextClass.
Import PtwControl PtwTags PtwClass.
From Huma Require Import HumaDutPtwNextPayload HumaDutMatchFtqLogic.
From Huma Require HumaWalkPte HumaPtw.
Import PtwPayload.
From Huma Require Import HumaDutPtwNextResult.
From Huma Require HumaPtwAccess.
From Huma Require Import HumaDutPtwNextAccess.
Import PtwAccess.
From Coq Require Import btauto.Btauto.
From Huma Require Import HumaDutPtwNextData HumaDutPtwNextDPaths HumaDutStqWrite.
From Huma Require Import HumaDutPipelineDataPermPins.
From Huma Require Import HumaDutPipelineDataPermGate HumaDutPtwNextDChoice HumaDutPtwNextDSolve HumaDutPtwNextDrobCheck
 HumaDutNpcDeepLoadTlbAlive HumaDutNpcDeepStaTlbAlive HumaDutNpcDeepLoadTlbReply HumaDutNpcDeepStaTlbReply
 HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepStaTlbPort HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepStaTlbLane
 HumaDutNpcDeepStaTlbMode HumaDutPipelineDataBypassConsumed.
From Huma Require Import HumaDutNpcDeepStaTlbOne HumaDutNpcDeepLoadTlbOne
 HumaDutNpcDeepStaTlbRows HumaDutNpcDeepLoadTlbRows
 HumaDutNpcDeepStaTlbResident HumaDutNpcDeepLoadTlbResident
 HumaDutNpcDeepStaTlbMerge HumaDutNpcDeepLoadTlbMerge
 HumaDutNpcDeepStaTlbCache HumaDutNpcDeepLoadTlbCache
 HumaDutNpcDeepStaTlbHitWay HumaDutNpcDeepLoadTlbHitWay
 HumaDutNpcDeepStaTlbChannel HumaDutNpcDeepLoadTlbChannel
 HumaDutNpcDeepStaTlbConsumed HumaDutNpcDeepLoadTlbConsumed
 HumaDutNpcDeepStaTlbSv32 HumaDutNpcDeepLoadTlbSv32 HumaDutNpcDeepStaTlbBitmap HumaDutPtwNextDport HumaDutPtwNextDLayout
 HumaDutPipelineDataPermChosen HumaDutPipelineDataPermHistory HumaDutArbBus HumaDutResultCheck HumaDutNpcBankCheck.
From Huma Require Import HumaDutPipelineDataPermTable HumaDutPipelineDataPermLeaf HumaDutMatchPath
 HumaDutNpcDeepStaTlbHistory HumaDutNpcDeepStaTlbFill HumaDutExLoadMux HumaDutPipelineDataGap.
From Huma Require Import HumaDutNpcDeepLoadTlbForward HumaDutNpcDeepStaTlbForward HumaDutPipelineDataPermChain HumaDutStqDataReg.
From Huma Require Import HumaDutPipelineDataPermWalk HumaDutPipelineDataPermRefill HumaDutPipelineDataPerm HumaDutPtwNextDFlow.
From Huma Require Import HumaDutPipelineDataDeniedPulse HumaDutPipelineDrobPulse HumaDutPipelineDrobStaPkt HumaDutPipelineDrobLoadPkt
 HumaDutStqStaMode HumaDutPtwNextDCache HumaDutPtwNextDCacheRows HumaDutPtwNextDLayout.
From Huma Require Import HumaDutPipelineDataDeniedGate HumaDutPipelineDataDeniedLeaf HumaDutPipelineDataDeniedTable HumaDutPipelineDataDeniedTree HumaDutPipelineDataDeniedWalk HumaDutPtwNextLanes HumaDutPipelineDataBypassSignals.
Module PipelineDataDeniedAccess.
Import PipelineDataBypassConsumed PipelineDataPermGate PipelineDataPermTable PipelineDataPermChosen PipelineDataPermPins PipelineDataDeniedTree.
Lemma result d st i (H:observed d st) (U:routed d st) (I:(i<7)%nat) (M:StqStaMode.direct st=false)
 (F:PipelineDataDeniedPulse.fault st i):
 if cached st i then good_access (flags st (lane i)) (effective st false) (word st 235490) (Nat.leb 4 i)=false
 else flag st 271550=true \/ good_access (word st 271555) (effective st false) (word st 235490) (Nat.leb 4 i)=false.
Proof.
 destruct (PipelineDataDeniedPulse.pulse _ _ _ H U I M F) as (_&O&N&C).
 assert (T:PtwDPaths.sense st (node_at i (cached st i))=true).
 { apply (branch _ _ _ H U I);clear - I O N C; do 7 (destruct i;[assumption || exact O || exact N || exact C|]);lia. }
 destruct (cached st i) eqn:D.
 - exact (PipelineDataDeniedGate.check _ _ _ _ H (PipelineDataPermPins.checked _ I) T).
 - refine (PipelineDataDeniedWalk.policy _ _ _ (bad i) H _ _).
   + clear - I. do 7 (destruct i;[cbn [PtwLanes.ids bad Nat.leb nth In];auto|]);lia.
   + unfold node_at in T.
     assert (A:exists p n,located p n (bad i) 1).
     { clear - I. destruct i;[exists 124%nat,177%nat;vm_compute;auto|].
       destruct i;[exists 124%nat,178%nat;vm_compute;auto|].
       destruct i;[exists 124%nat,179%nat;vm_compute;auto|].
       destruct i;[exists 124%nat,180%nat;vm_compute;auto|].
       destruct i;[exists 129%nat,685%nat;vm_compute;auto|].
       destruct i;[exists 129%nat,686%nat;vm_compute;auto|].
       destruct i;[exists 129%nat,687%nat;vm_compute;auto|]. lia. }
     destruct A as [p [n K]]. change (PtwDPaths.sense st (PtwDPaths.place (NpcDeepLoadTlbPort.fulltap (L (bad i) p n)) 0)=true) in T.
     rewrite (NpcDeepLoadTlbPort.sense_of _ _ (L (bad i) p n) H K) in T. exact T.
Qed.
Lemma refill d st i (H:observed d st) (U:routed d st) (I:(i<7)%nat)
 (C:cached st i=true) (B:flag st (id(PtwDport.bypass(chan i)))=true):
 flags st (lane i)=word st 271555.
Proof.
 unfold flags,cached in *. unfold bank in C. destruct (Nat.ltb i 4) eqn:D.
 - apply Nat.ltb_lt in D.
   set (j:=i) in *. pose proof D as J.
   assert (Eq:chan j=NpcDeepLoadTlbChannel.channel j /\ id(xl(lane j))=NpcDeepLoadTlbSv32.xlat j)
    by (clear - J;do 4 (destruct j;[split;reflexivity|]);lia).
   rewrite (proj1 Eq) in B. rewrite (proj2 Eq).
   destruct (NpcDeepLoadTlbChannel.links _ J) as (_&_&_&_&A&F&G).
   rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ G
     (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ F))), (NpcDeepLoadTlbForward.inactive _ _ _ H U J C),orb_false_r in B.
   exact (PipelineDataPermRefill.Load.data _ _ _ H U J B).
 - apply Nat.ltb_ge in D.
   set (j:=(i-4)%nat) in *. assert (J:(j<3)%nat) by (unfold j;lia). assert (E:i=(4+j)%nat) by (unfold j;lia). rewrite E in B|-*.
   assert (Eq:chan (4+j)%nat=NpcDeepStaTlbChannel.channel j /\ id(xl(lane (4+j)%nat))=NpcDeepStaTlbSv32.xlat j)
    by (clear - J;do 3 (destruct j;[split;reflexivity|]);lia).
   rewrite (proj1 Eq) in B. rewrite (proj2 Eq).
   destruct (NpcDeepStaTlbChannel.links _ J) as (_&_&_&_&A&F&G).
   rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ G
     (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ F))), (NpcDeepStaTlbForward.inactive _ _ _ H U J C),orb_false_r in B.
   exact (PipelineDataPermRefill.Sta.data _ _ _ H U J B).
Qed.
End PipelineDataDeniedAccess.
