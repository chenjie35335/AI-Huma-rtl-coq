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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutWalkNextBareTrace HumaDutWalkNextBareGroup HumaDutMatchSource HumaDutMatchDiagField
 HumaDutWalkNextBarePhase HumaDutNpcDeepJalIqNop HumaDutMatchDiagLive HumaDutMatchFront
 HumaDutIqWordTrace HumaDutNpcDeepJalIqOrigin HumaDutWalkNextIqOrigin.
From Huma Require Import HumaDutIqWordGroup HumaDutNpcDeepJalIqFirst
 HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqAbsent HumaDutNpcDeepJalIqGroup
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqCode HumaDutNpcDeepJalIqInstr
 HumaDutWbRobRetained HumaDutFrontPacket HumaDutMatchDiagTrace.
From Huma Require Import HumaDutFrontLane HumaDutMatchRobPath HumaDutMatchReplay HumaDutMatchDecodeBus
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutFrontSweep HumaDutNpcDeepJalIbOrigin
 HumaDutNpcDeepJalIbQueue HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbEntry
 HumaDutNpcDeepJalIbUnique HumaDutMatchFtqEdge.
From Huma Require Import HumaDutNpcDeepJalIbAgeCover HumaDutPipelineRetired HumaDutNpcDeepJalIbAgeOrigin HumaDutStqFastTypeQBPack.
From Huma Require Import HumaDutRobTagTrace HumaDutGprOriginMatch HumaDutGprOrigin.
From Huma Require Import HumaDutNpcDeepJalIbAgeBound HumaDutNpcDeepJalIbAgeRestart HumaDutMatchPipeEdge
 HumaDutRobDoneEnqueue HumaDutMatchDecodeBus.
From Huma Require Import HumaDutRobDoneHistory HumaDutMatchRead.
From Huma Require Import HumaDutSharedIssue HumaDutPriority HumaDutGprOriginLink
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor.
From Huma Require Import HumaDutSequential.
From Huma Require Import HumaDutNpcDeepJalIbAgeStock HumaDutNpcDeepJalIbAgeGeneration HumaDutWbRobGeneration.
From Huma Require Import HumaDutNpcDeepJalRecControl.
From Huma Require Import HumaDutPipelineLast HumaDutNpcDeepJalRecAll HumaDutNpcDeepJalRecRank.
From Huma Require Import HumaDutNpcDeepJalRecClean HumaDutStqFastTypeQBCpControl
 HumaDutStqFastTypeQNoA HumaDutStqFastTypeQBUnited HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutPipelineActive HumaDutPipelineValid HumaDutStqFastTypeQBOrigin HumaDutGprOriginCommit.
From Huma Require Import HumaDutPipelineFrontFault HumaDutPipelineIqFault
 HumaDutPipelineRobFault HumaDutPipelineIbFault HumaDutPipelineExtend HumaDutPipelineLanes
 HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbMux HumaDutExMulMask
 HumaDutFrontRetired HumaDutMatchDiagJoint HumaDutMatchDiagVa HumaDutMatchDiag
 HumaDutContNextGate HumaDutMatchDiagAll.
Module PipelineFtqFault.
Import MatchFront MatchDecodeBus MatchFtqRead NpcDeepJalIbOrigin NpcDeepJalIbQueue.
Section Packed.
Import ExMulMask NpcDeepJalIbEntry NpcDeepJalIbMux NpcDeepJalIbTable NpcDeepJalIbSelected.
Lemma fault_bit d st l: observed d st -> 0<=l<8 ->
 StqWrite.cut (entry st l) 10 1=word st (PipelineIqFault.stage l).
Proof.
 intros H B. destruct (fields _ B) as (_&_&_&_&_&(_&_&[_ I]&_)&_).
 pose proof (proj1 (good_tap _ _ H 1 _ ltac:(lia) I)) as R.
 change (0<=word st (inst l+1)<2^1) in R.
 unfold entry,field,ExMulMask.pin. cbn [ExMulMask.data ExMulMask.width pick offset key].
 repeat (rewrite StqWrite.cut_split by lia; repeat match goal with |- context [if ?x then _ else _] => let v:=eval vm_compute in x in change x with v; cbn iota end).
 repeat rewrite StqWrite.cut_zero by lia. repeat rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma sent d st q l:observed d st -> (q<72)%nat -> selects st q l -> 0<=l<8 ->
 StqWrite.cut (word st (port q)) 10 1=word st (PipelineIqFault.stage l).
Proof.
 intros H I S B. destruct (found _ I) as [N A]. unfold selects in S.
 unfold port. rewrite (MatchFtqBus.same _ _ _ _ _ (NpcDeepJalIbMux.data _ _ H pages (route q) ltac:(lia) A)),(single _ _ _ S).
 exact (fault_bit _ _ _ H B).
Qed.
End Packed.
Lemma select_fault init env s a m h q: DutTrace.legal init env s a -> (m<8)%nat ->
 origin s a m=Some (h,q) -> (queued (cycle s a) m<>cleared \/ StqFastTypeQBPack.lane (cycle s a) m=true) ->
 exists l,(h<=a)%nat /\ 0<=l<8 /\ NpcDeepJalIqHeld.valid (cycle s h) l /\
 MatchFtqEdge.writes (cycle s h) (word (cycle s h) 255825)=true /\
 queued (cycle s a) m=NpcDeepJalIbEntry.triple (cycle s h) l /\
 StqWrite.cut (word (cycle s a) (queue_key m)) 10 1=word (cycle s h) (PipelineIqFault.stage l).
Proof.
 intros L M O N. destruct (recovered _ _ _ _ _ _ _ L M O) as (B&I&F).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L B)) as [d H].
 assert (S0:exists l,NpcDeepJalIbSelected.selects (cycle s h) q l).
 { destruct N as [N|V].
   - apply (NpcDeepJalIbSelected.nonzero _ _ _ H I (NpcDeepJalIbUnique.onehot _ _ _ H I)).
     intro X. apply N. rewrite F. unfold send. unfold cycle in *. rewrite X. apply MatchDecodeBus.zero.
   - exact (PipelineValid.selected _ _ _ _ _ _ _ L M O V). }
 destruct S0 as [l D].
 destruct (NpcDeepJalIbSelected.selected _ _ _ _ H I D) as (R&V&W&C).
 exists l. split;[exact B|]. split;[exact R|]. split;[exact V|]. split;[exact W|].
 split;[exact (eq_trans F C)|].
 exact (eq_trans (PipelineIbFault.recovered _ _ _ _ _ _ _ L M O) (sent _ _ _ _ H I D R)).
Qed.
Lemma retired init env s j i:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j -> (i<8)%nat -> MatchDiagJoint.active env j (fst(s j)) i ->
 FrontRetired.route env s j i ->
 MatchDiagTrace.view (MatchSource.group env s j i) MatchDiagField.Fault=MatchDiagVa.rob_fault (fst(s j)) i.
Proof.
 intros L No I0 E (a&m&h&q&R&(N&Q&D)&O&P&U).
 rewrite (PipelineRobFault.retired _ _ _ _ _ _ _ L I0 E No R).
 destruct (MatchRobPath.bounds _ _ _ _ _ _ R) as [M A].
 destruct (select_fault _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) M O N)
   as (l&B&I&V&W&C&Y0).
 rewrite C in Q,D. change (word (cycle s h) 255825=ftq (cycle s j) i) in Q.
 change (l=lane (cycle s j) i) in D. subst l.
 assert (Known:FrontSweep.known s j (ftq (cycle s j) i)).
 { exists h. split;[lia|rewrite <- Q;exact W]. }
 assert (Only:forall b, MatchFtqOrigin.last_write s j (ftq (cycle s j) i) b -> b=h).
 { intros b (J&X&Z). rewrite <-Q in X,Z.
   destruct (Nat.lt_trichotomy b h) as [Y|[Y|Y]];auto.
   - specialize (Z h ltac:(lia)). unfold cycle,MatchReplay.at_cycle in *. congruence.
   - specialize (U b ltac:(lia)). unfold cycle,MatchReplay.at_cycle in *. congruence. }
 destruct (FrontPacket.origin _ _ _ _ _ L Known) as (b&k&t&p&Path).
 specialize (Only b (proj1 (proj2 (proj2 (proj2 Path))))). subst b.
 pose proof (PipelineFrontFault.packet _ _ _ _ _ _ _ _ _ _ L I Path V) as X.
 destruct Path as (_&_&_&_&_&Sent&_).
 unfold MatchSource.group,MatchSource.provenance_at. rewrite Sent.
 exact (eq_sym (eq_trans Y0 X)).
Qed.
Import MatchDiagJoint.
Theorem ports init env s j:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j -> forall i,(i<8)%nat ->
 forall n,(n<4)%nat -> DutTrace.guarded (fst(s j)) (MatchDiag.report i n).
Proof.
 intros L N i I n T.
 destruct (Nat.eq_dec n 3) as [->|B];[|exact (PipelineLanes.ports _ _ _ _ L N i I n ltac:(lia))].
 apply (proj2 (reduction _ _ _ _ i 3 L I ltac:(lia))). intros [R V].
 destruct (ContGate.context _ _ _ _ L) as (d&_&_&Z).
 assert (B:ContGate.rst (fst(s j))=true).
 { destruct (ContGate.rst (fst(s j))) eqn:X;[reflexivity|].
   destruct R as [_ R],Z as [_ Z]. rewrite R in Z. discriminate. }
 destruct (PipelineExtend.extend _ _ _ _ _ L N I B V) as (e&u&P&M&E&A&D).
 pose proof (DutEdge.previous _ _ _ _ P) as J.
 pose proof (FrontRetired.active _ _ _ _ P) as X. cbv zeta in X. rewrite A in X.
 specialize (X E (FrontRetired.history _ _ _ _ J M)).
 assert (F:DutTrace.guarded (fst(u j)) (MatchDiag.report i 3)).
 { apply (proj2 (reduction _ _ _ _ i 3 J I ltac:(lia))). intro G.
   cbn [checks]. unfold selected. rewrite (MatchSource.recorded _ _ _ _ _ J).
   exact (retired _ _ _ _ _ J M I G X). }
 rewrite (proj1 (D j (le_n j))) in F.
 exact (proj1 (reduction _ _ _ _ i 3 L I ltac:(lia)) F (conj R V)).
Qed.
Theorem all_slots init env s j:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j -> MatchSource.diagnostics env s j.
Proof.
 intros L N. apply (proj1 (MatchSource.reduce_diagnostics _ _ _ _ L)).
 apply (proj2 (MatchDiagAll.reduction_all _ _ _ _ L)). intros i I.
 exact (proj1 (MatchDiagAll.slot _ _ _ _ _ L I) (ports _ _ _ _ L N i I)).
Qed.
End PipelineFtqFault.
