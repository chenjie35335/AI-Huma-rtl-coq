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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutNpcDeepRelay HumaDutNpcNextRead HumaDutNpcNextTable
 HumaDutNpcNextStage HumaDutNpcNextCapture HumaDutNpcNextReplay HumaDutNpcNextPorts
 HumaDutNpcNextPending HumaDutPrfEdge HumaDutRobDonePhysical HumaDutRobDoneProgress HumaDutStq HumaDutNpc.
From Huma Require Import HumaDutNpcDeepRecord HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextControl
 HumaDutPclenDecode HumaDutLoadHistory HumaDutSeqTotal HumaDutSeqCompare.
From Huma Require Import HumaDutNpcDeepDecision HumaDutPclenQueue HumaDutMatchReplay HumaDutMatchRobPath
 HumaDutPclenSharedNext HumaDutModeNextPolicy HumaDutChecker HumaDutNoWrite HumaDutFetchLine HumaDutRdStep
 HumaDutIrqExact HumaDutIrqPolicy HumaDutSlotsBank0 HumaDutCapture0 HumaDutEdgeRetire HumaDutMemStep HumaDutLdEnable HumaDutRedirect.
From Huma Require Import HumaDutNpcDeepPulse HumaDutNpcDeepQuiet HumaDutNpcDeepQueue.
From Huma Require Import HumaDutNpcDeepProtect.
From Huma Require Import HumaDutNpcDeepAgree HumaDutNpcDeepExposed.
From Huma Require Import HumaDutNpcDeepFtq HumaDutNpcDeepRob HumaDutNpcDeepRaw HumaDutStqFastTypeLink.
From Huma Require Import HumaDutGprOrigin HumaDutMatchDecodeBus.
From Huma Require Import HumaDutWbRobLatest HumaDutWbRobOrigin HumaDutWbRobEdge HumaDutRobDonePhysical.
Module NpcDeepIqLatest.
Import MatchRobPath MatchDecodeBus.
Definition route (s:nat->IFF) j n t m :=
 WbRobLatest.last s j n t /\
 WbRobOrigin.choice (fst (s (S t))) n = Some (row m).
Lemma newest s j n : GprOrigin.replay s j n<>0 ->
 exists t m, route s j n t m /\ (m<8)%nat /\
 GprOrigin.replay s j n=word (fst(s t)) (in_key m) /\
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
Proof.
 induction j as [|j IH];[contradiction|]. destruct j as [|j];[contradiction|].
 cbn [GprOrigin.replay]. fold (GprOrigin.replay s (S j) n).
 destruct (flag (fst (s (S j))) PhysicalGuard.running) eqn:R;[|contradiction].
 destruct (WbRobEdge.replaced (fst(s (S j))) n) eqn:A.
 - unfold GprOrigin.packet_at. destruct (WbRobOrigin.choice (fst(s (S j))) n) as [r|] eqn:O;[|contradiction].
   intro NZ. destruct (selected _ _ _ O) as [B P]. exists j,(index r).
   split.
   + split;[split;[lia|split;[exact A|intros q Q;lia]]|now rewrite P].
   + split;[exact B|]. split;[unfold in_key;now rewrite P|].
     intros q Q. replace q with (S j) by lia. exact R.
 - intro NZ. destruct (IH NZ) as (t&m&[[T [B U]] O]&M&E&H).
   exists t,m. split.
   + split;[split;[lia|split;[exact B|]]|exact O].
     intros q Q. destruct (Nat.eq_dec q (S j));[subst;exact A|apply U;lia].
   + split;[exact M|]. split;[exact E|].
     intros q Q. destruct (Nat.eq_dec q (S j));[subst;exact R|apply H;lia].
Qed.
End NpcDeepIqLatest.
