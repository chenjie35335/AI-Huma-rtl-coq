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
From Huma Require Import HumaDutEdge HumaDutLoadCore HumaDutReadZero HumaDutMatchDecodeBus
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutCsrIrq HumaDutReadRoute HumaDutIssueHistory HumaDutMatchPipeEdge HumaDutPipelineIssue.
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady HumaDutNpcDeepLdIqOcc HumaDutWbRobMask HumaDutGprPermitPins HumaDutGprPositiveMask HumaDutStq HumaDutRobFlags HumaDutReclaim HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqActive HumaDutNpcDeepLdIqWrite
 HumaDutNpcDeepLdIqRead HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqPop
 HumaDutNpcDeepLdIqExclusive HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqAllocated HumaDutNpcDeepLdIqSingle
 HumaDutNpcDeepLdIqGrant HumaDutNpcDeepLdIqCurrent HumaDutNpcDeepLdIqEdge HumaDutNpcDeepLdIqFf
 HumaDutNpcDeepLdPulse HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine HumaDutGprIqMask
 HumaDutWbRobRetained HumaDutGprOpIqPacket HumaDutMatchExtract.
Import Bus LoadLogic ReadZero NpcDeepLdIqLayout NpcDeepLdIqReady NpcDeepLdIqStage NpcDeepLdIqStay
  WbRobRetained NpcDeepLdIqEdge.
Module NpcDeepLdIqHistory.
Definition token (s:nat->IFF) t p j:=exists i,
 PipelineIssue.bound 64 active s t j i /\
 pick (fst(s(S t))) 1 (put i p)=1 /\
 pop (fst(s j)) i=true /\
 (forall n,(S(S t)<=n<j)%nat -> pop (fst(s n)) i=false).
Definition payload st p:=GprOpIqPacket.payload (word st (port p)).
Definition valid st p:=(p<6)%nat /\ flag st (id (NpcDeepLdIqExclusive.valid p))=true.
Theorem source init env s j r:
 DutTrace.legal init env s j -> (0<j)%nat -> In r NpcDeepLdLine.ports ->
 NpcDeepLdSample.iqfire (fst(s j)) r=true ->
 exists t p,token s t p j /\ valid (fst(s(S t))) p /\
 (forall q,(S t<=q<j)%nat -> PipelineOccupancy.running env s q) /\
 same (NpcDeepLdSample.data (fst(s j)) r) (payload (fst(s(S t))) p).
Proof.
 intros L K I F. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (NpcDeepLdIqGrant.port _ I) as (B&E&C).
 unfold NpcDeepLdSample.iqfire in F. rewrite E in F.
 destruct (NpcDeepLdIqGrant.selected _ _ _ H B F) as (i&Y&Z0).
 pose proof (NpcDeepLdIqCurrent.current _ _ _ _ H B Y Z0) as V.
 pose proof (NpcDeepLdIqPop.consumed _ _ H _ _ B Y F Z0) as D.
 pose proof (NpcDeepLdIqOneHot.selected _ _ _ _ H B Y Z0) as A.
 destruct (PipelineOccupancy.latest 64 live active init env s j i
   (fun u Lu=>PipelineOccupancy.previous init env s u _ _ _ _ _ _ _ _ _ Lu
     (proj1 (NpcDeepLdIqStage.verified _ Y)) (NpcDeepLdIqOcc.ports _ Y)) L K Y V) as (t&W&X&R).
 pose proof (prefix _ _ _ _ (S t) L ltac:(pose proof (proj1 W);lia)) as Lt.
 destruct (Frame.at_edge _ _ _ _ Lt) as [g G].
 destruct (NpcDeepLdIqAllocated.allocation _ _ _ G Y X) as (p&P&U&Q).
 exists t,p. split.
 - exists i. split;[exact W|]. split;[exact U|]. split;[exact D|].
   exact (IssueHistory.retained (DutTrace.legal init env s) (fun n=>live (fst(s n)) i)
     (fun n=>active (fst(s n)) i) (DutEdge.previous init env s)
     (fun n=>pop (fst(s n)) i=false) (fun n Ln=>retained _ _ _ _ _ Ln Y)
     (S(S t)) j L (proj2 (proj2 W)) V).
 - split;[exact (conj P Q)|]. split;[exact R|].
   unfold NpcDeepLdSample.data. rewrite C.
   exact (PipelineIssue.transfer 64 6 4 held active (fun i=>id (fresh i)) port arg put take same
     ltac:(intros x f;reflexivity) trans step NpcDeepLdIqActive.fire NpcDeepLdIqWrite.write NpcDeepLdIqRead.read
     init env s t j i p _ L (fun q M=>proj2 (proj2 (R _ M))) W B
     (NpcDeepLdIqOrder.selected _ _ G _ _ Y P U) A).
Qed.
Theorem once init env s k t p a b:DutTrace.legal init env s k ->
 (a<=k)%nat -> (p<6)%nat -> token s t p a -> token s t p b -> a=b.
Proof.
 intros L K P (i&(T&I&_)&X&D&R) (h&(U&J&_)&Y&E&F).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 assert (i=h).
 { destruct (Nat.lt_trichotomy i h) as [Z0|[Z0|Z0]];[|assumption|].
   - exfalso. exact (NpcDeepLdIqSingle.least _ _ _ _ H P J Y _ Z0 X).
   - exfalso. exact (NpcDeepLdIqSingle.least _ _ _ _ H P I X _ Z0 Y). }
 subst h. destruct (Nat.lt_trichotomy a b) as [Z0|[Z0|Z0]];[|assumption|].
 - rewrite (F a ltac:(lia)) in D. discriminate.
 - rewrite (R b ltac:(lia)) in E. discriminate.
Qed.
End NpcDeepLdIqHistory.
