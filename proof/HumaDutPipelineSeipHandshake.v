From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutPriority HumaDutEdge HumaDutGprOrigin
 HumaDutLdEnable HumaDutStqFastTypeQNoA HumaDutFrontRetired HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Frame Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobPacket
 HumaDutWbRobCommit HumaDutLoadCore HumaDutReadZero.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutReadZero HumaDutPipelineDelivery
 HumaDutRobDonePort.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutWbRobOwned HumaDutGprOrigin HumaDutStqWrite HumaDutBus
 HumaDutLdEnable.
From Huma Require Import HumaDutNpcDeepLdIqTicket HumaDutStqFastTypeQBHeldCover HumaDutArbExec.

From Huma Require Import HumaDutPipelineRecovery.

From Huma Require Import HumaDutPipelineSeipClass HumaDutPipelineSeipEmission HumaDutCsrPathClassHistory
 HumaDutCsrPathGroupDone HumaDutStqFastTypeQBHeldSelectAlu HumaDutNpcDeepLdIqMemory
 HumaDutNpcDeepPartSource HumaDutGprIqFire HumaDutRobFlags HumaDutPipelineJoint
 HumaDutWbRobLoadFire HumaDutWbRobGeneration HumaDutRobDoneHistory HumaDutNpcDeepTagUnited HumaDutCsrPathRequest HumaDutCsrPathProgress HumaDutCsrPathHead.
From Huma Require Import HumaDutSlots HumaDutPipelineSeipOwner HumaDutPipelineSeipAddress HumaDutCsrPathLink
 HumaDutCsrPathWindow HumaDutCsrPathSerialLive HumaDutCsrPathBundle HumaDutCsrPathRoute HumaDutSequential
 HumaDutCsrNormalBuffer HumaDutCsrNormalHistory HumaDutCsrPathAllocation HumaDutCsrPathCommit
 HumaDutGprIqDispatch HumaDutCsrPathIqPairControl HumaDutCsrPathGpr.

From Huma Require Import HumaDutCsrPathCompletion HumaDutPipelineSeipReadPins HumaDutPipelineSeipRegister
 HumaDutWbRobTransition HumaDutCsrNormalSlotGate HumaDutCsrNormalSlotHistory HumaDutCsrNormalIssue
 HumaDutMatchDecodeBus HumaDutWbRobRetained
 HumaDutPipelineSeipKnownBus HumaDutPipelineSeipProgress.
From Huma Require Import HumaDutRetire HumaDutGuard HumaDutCsrIrq.
From Huma Require Import HumaDutStore.
Import LoadLogic NativeStore.
Module PipelineSeipHandshake.
Definition read (s:nat->IFF) k i x h :=
 let u:=CsrNormalSlotHistory.last_load s h in let st:=fst(s h) in
 let n:=RobPhysical.index (fst(s k)) i in
 (u<h<k)%nat /\ CsrNormalIssue.handshake (fst(s u))=true /\
 CsrPathLink.fields (fst(s u)) x /\
 CsrPathLink.unflushed s h k /\ WbRobTransition.clears s h n /\
 flag st 57471=true /\ flag st 52768=true /\
 CsrNormalBuffer.issue st=false /\ flag st 53424=true /\
 CsrNormalBuffer.idx st=bitSlice x 20 32 /\
 flag st 53436=true /\ word st 53437=word st 57202.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let i:=Slots.slot (env(S k)).
Let old:=fst(s k).
Let x:=Sequential.fetch env s k i.
Hypothesis L:DutTrace.legal init env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) old i.
Hypothesis R:StqFastTypeQNoA.rv32im s k.
Hypothesis T:LdEnable.trap old=false.
Hypothesis K:CsrPathRequest.candidate x=true.
Hypothesis A:In (bitSlice x 20 32) PipelineSeipKnownBus.addresses.
Hypothesis W:CsrPathRequest.write x=false.
Lemma clears:exists h,
 CsrPathWindow.live s h k /\ CsrPathLink.unflushed s h k /\
 WbRobTransition.clears s h (RobPhysical.index old i) /\
 flag (fst(s h)) 57471=true /\ flag (fst(s h)) 52753=false /\ flag (fst(s h)) 56672=false.
Proof.
 pose proof (PipelineSeipRegister.decoded _ _ _ _ L E R T K A) as Ty.
 destruct (PipelineSeipOwner.contract _ _ _ _ _ L E R Ty) as [D Guard].
 pose proof (proj1 (proj1 (orb_false_iff _ _) T)) as IRQ.
 pose proof (proj1 (CsrPathClassHistory.decoded _ _ _ _ _ L E Ty)) as X.
 destruct (CsrPathGroupDone.system _ _ _ _ _ L E IRQ D X) as (t&m&O&j&J&Y&F&_).
 destruct (Guard t m O j J Y) as [Load Port]. destruct F as [(w&l&r&M&B&Tag)|Q];[|contradiction].
 destruct (Port w l r M B Tag) as [G [ALU MUL]]. unfold WbRob.enabled in B. rewrite G in B.
 destruct O as [[_ [C _]] _].
 exists j. split;[|split;[intros q Z0;exact (proj1 (proj2 (C q ltac:(lia))))|exact (conj Y (conj B (conj ALU MUL)))]].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ j P ltac:(lia))) as [d H].
 pose proof (CsrPathCompletion.port _ _ H B ALU MUL) as Live.
 split;[lia|]. split;[exact Live|]. intros q U.
 destruct (MatchDecodeBus.reset _ _ _ _ (WbRobRetained.prefix _ _ _ _ q P ltac:(lia))) as [a [H0 Z]].
 pose proof (proj2 (proj1 (C q ltac:(lia)))) as V. change (sfind 2 (env q)=value 1 1) in V.
 assert (Pow:MatchDecodeBus.powered (env q)=true) by (unfold MatchDecodeBus.powered,flag,word;rewrite V;reflexivity).
 unfold CsrPathWindow.keep. rewrite (CsrPathProgress.quiet _ _ H0 (proj1 (proj2 (C q ltac:(lia))))).
 unfold flag,word. rewrite (proj2 (Retire.reset_path _ _ _ H0 Z)),Pow. reflexivity.
Qed.
Theorem observed_read:exists h, read s k i x h.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct clears as (h&V&U&Cleared&Done&ALU&MUL).
 destruct (CsrPathSerialLive.trace _ _ _ _ _ _ L E V U) as (Kind&u&p&G&row&[Z [_ Take]]&Put).
 assert (D:CsrPathLink.fields (CsrPathLink.src s h) x).
 { unfold x,i. rewrite <- (PipelineSeipProgress.source _ _ _ _ L E R). refine (proj2 (CsrPathAllocation.single _ _ _ _ _ _ L E T Kind (conj V (or_intror U))
    (proj1 (CsrPathClassHistory.decoded _ _ _ _ _ L E Kind)) _)).
   intros t m A0. destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P A0 G) as [<- <-].
   apply (GprIqDispatch.select _ _ _ _ _ _ _ P A0
     (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E Kind) _ _ A0)).
   exists row,0%nat. split;[exact Z|]. split;[lia|]. split;[reflexivity|exact (conj Put Take)]. }

 pose proof (eq_trans (CsrPathLink.issue _ _ _ _ _ _ P V D) W) as Off.
 destruct V as (J&F&Keep).
 pose proof (WbRobRetained.prefix _ _ _ _ (S h) P ltac:(lia)) as Ph.
 destruct (CsrNormalSlotHistory.step _ _ _ _ Ph) as (d & d' & b' & H & _ & _ & Reset & Nonzero).
 assert (On:b'=true).
 { pose proof (proj1 (andb_prop _ _ (Keep h ltac:(lia)))) as X.
   unfold flag,word in X. rewrite (proj2 (Retire.reset_path _ _ _ H Reset)) in X.
   destruct b';[reflexivity|discriminate]. }
 pose proof (DutEdge.previous _ _ _ _ Ph) as P0.
 destruct (CsrNormalSlotHistory.past _ _ _ _ P0 (Nonzero On) (CsrNormalSlotGate.live _ _ H F))
   as (T0&Load&_&_&_&_&_&_&Addr).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ P0 (Nat.lt_le_incl _ _ T0))) as [z H0].
 rewrite (CsrNormalIssue.accepted _ _ H0) in Load.
 pose proof (PipelineSeipReadPins.read_enable _ _ H F Off) as Read.
 exists h. split;[lia|]. split;[exact Load|]. split;[exact D|].
 split;[exact U|]. split;[exact Cleared|]. split;[exact Done|]. split;[exact F|].
 split;[exact Off|]. split;[exact Read|]. split.
 - rewrite (PipelineSeipReadPins.address _ _ H F),Addr. exact (proj2 (proj2 (proj2 D))).
 - exact (PipelineSeipReadPins.data _ _ H F ALU MUL Read).
Qed.
End Step.
End PipelineSeipHandshake.
