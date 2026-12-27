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
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutReadZero HumaDutPipelineDelivery HumaDutCsrPathRowIssue HumaDutGprIqLayout
 HumaDutRobDonePort.
From Huma Require Import HumaDutGprLastOp HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprIqHistory HumaDutWbRobOwned HumaDutWbRobOrigin
 HumaDutGprOrigin HumaDutStqWrite HumaDutBus HumaDutLdEnable.
From Huma Require Import HumaDutNpcDeepLdIqTicket HumaDutNpcDeepLdIqSplit
 HumaDutStqFastTypeQBHeldCover HumaDutArbExec.

From Huma Require Import HumaDutNpcDeepLdIqFeed HumaDutPipelineRecovery HumaDutGprIqDispatch.

From Huma Require Import HumaDutMoveRoute HumaDutPipelineImmediateDrive
 HumaDutPipelineImmediateTrace HumaDutPipelineImmediatePacket HumaDutPipelineImmediateLatch
 HumaDutPipelineImmediateSource HumaDutPipelineImmediateAlu HumaDutCsrPathIq
 HumaDutPipelineImmediateOrdinary.
From Huma Require Import HumaDutPipelineImmediateOp HumaDutPipelineImmediateEval.
From Huma Require Import HumaDutWbRobOrdinary HumaDutGprLastOp HumaDutStatusBits.
From Huma Require Import HumaDutNpcDeepLdIqFeed.
Module PipelineFlexible.
Import PipelineImmediateTrace.
Import WbRob WbRobRetained WbRobNonzero LoadLogic ReadZero StqFastTypeQBHeldSelectAlu.
Lemma forward init env s k i t m p (rel:Z->Z->Prop) op x (usepc:bool) :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 imm_bit x=PipelineImmediateEval.immediate op -> PipelineImmediateOp.matches op x ->
 PipelineImmediateEval.top op (bitSlice x 25 32) ->
 (op<>PipelineImmediateEval.Plus -> usepc=false) ->
 WbRobOrdinary.ordinary s t m ->
 PipelineImmediateSource.flags (fst(s(S t))) m x (WbRobOwned.rename s t m) usepc ->
 let n:=RobPhysical.index (fst(s k)) i in
 allocated_lane s k n t m -> (S(S t)<=p<k)%nat ->
 ( forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, StqFastTypeQBHeldRelay.prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 rel (NpcDeepLdIqFeed.src1 (fst(s q)) u) (if PipelineImmediateEval.immediate op then imm x else NpcDeepLdIqFeed.src2 (fst(s q)) u)) ->
 usepc=false -> (PipelineImmediateEval.immediate op=true ->
 PipelineImmediateSource.controls (fst(s(S t))) m x (WbRobOwned.rename s t m) /\ supported x) ->
 forall w l r,In (w,(l,r)) mapping -> enabled (fst(s p)) w=true -> rob_idx (fst(s p)) w=Z.of_nat n ->
 WbRobPacket.allowed (fst(s p)) w=true /\ WbRobPacket.writes (fst(s p)) w=true /\
 regtag (fst(s p)) w=WbRobOwned.rename s t m /\
 exists a y, rel a y /\ PipelineImmediateOp.execution op (fst(s p)) usepc a y (id (ArbExec.result r)).
Proof.
 intros L E R Sbit Match Top Mode Ord Ctrl n A P D Pc Reg w l r M X Z.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ K R) as B.
 destruct (PipelineRecovery.ticket _ _ _ _ K B) as [Launch Guard].
 pose proof (StqFastTypeQBHeldCover.maintained NpcDeepLdIqTicket.circuit init env s k K B
  (FrontRetired.pending _ _ _ _ K B) Launch Guard) as History.
 destruct (StqFastTypeQBHeldRelay.lookup _ _ _ M) as (u&U&->&Route).
 assert (N:(n<128)%nat) by (destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_);exact(proj1(RobPort.coordinates _ _ V I))).
 destruct (History p n u ltac:(lia) N U X Z) as (q&CT&[(Q&F&Tag&Run) _]&_&_&Em).
 destruct (PipelineImmediateAlu.fired_flags init env s k i t m p q u _ _ L E A Ctrl ltac:(lia) ltac:(lia) Em Run) as (Birth&Fire).
 pose proof (D u U X Z) as Values.
 pose proof (prefix _ _ _ _ p K ltac:(lia)) as Pp.
 pose proof (prefix _ _ _ _ q K ltac:(lia)) as Qq.
 destruct (Frame.at_edge _ _ _ _ Pp) as [d H].
 pose proof (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A))) as Win.
 destruct (Win p ltac:(lia)) as (Power&Clear&_).

 assert (Sel:selected (fst(s p)) u /\ StqFastTypeQBHeldRelay.prior s p n u q).
 { destruct (Frame.at_edge _ _ _ _ Qq) as [e J].
   destruct CT as [I|[[I [D0 _]]|[-> [_ [D0 _]]]]];[exact I| |].
   - assert (I0:(u<4)%nat) by (destruct u as [|[|[|[|u]]]];try lia;contradiction).
     rewrite (NpcDeepLdIqSplit.single _ _ J u I0 D0) in Fire. discriminate.
   - change (flag (fst(s q)) 52756=true) in Fire. rewrite (NpcDeepLdIqSplit.serial _ _ J D0) in Fire. discriminate. }
 destruct Sel as [Sel Delay].

 destruct Em as (_&_&_&_&Fresh&_).
 destruct (CsrPathRowIssue.identify _ _ _ k q n u K ltac:(lia) N U F Tag Fresh
   (fun v V=>proj2 (proj2 (proj1 A)) v ltac:(lia))) as (b&h&A0&o&[W [Y G]]&Placed).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ K A0 A) as [-> ->].
 assert (I0:GprIqDispatch.route s t m q (GprIqLayout.arg u)).
 { exists o,u. exact (conj W (conj U (conj eq_refl (conj Placed G)))). }
 pose proof (GprIqDispatch.select _ _ _ _ _ _ _ K A
    Ord _ _ I0) as Grant.
 specialize (Values _ Delay Grant).
 destruct Delay as (_&_&_&_&Hold&_).

 pose proof (GprIqHistory.arrived init env s t m q (GprIqLayout.arg u) Qq
   (fun v (V:(S t<=v<q)%nat)=>WbRobCommit.running _ _ _ _ (prefix _ _ _ _ v K ltac:(lia))
     (proj1 (Win v ltac:(lia)))) (GprIqGrant.select _ _ _ _ _ _ _ Qq Grant)) as Arr.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) K ltac:(lia))) as [e J].
 assert (Bound:0<=WbRobOwned.rename s t m<2^7).
 { unfold WbRobOwned.rename,WbRobOrigin.tag,StqWrite.cut. exact (bitSlice_bounds 161 (161+7) _). }
 pose proof (PipelineImmediatePacket.transfer_flags _ _ _ _ _ _ _ J (proj1 (proj1 (proj2 A))) Bound Ctrl Arr) as Sent.
 set (a:=NpcDeepLdIqFeed.src1 (fst(s q)) u).
 set (y:=if PipelineImmediateEval.immediate op then imm x else NpcDeepLdIqFeed.src2 (fst(s q)) u).
 assert (Left:(if usepc then word (fst(s q)) (PipelineImmediateLatch.insn_pc u) else a)=a) by now rewrite Pc.
 assert (Value:(if PipelineImmediateEval.immediate op then StatusBits.field (NpcDeepLdIqFeed.packet (fst(s q)) u) 75 32 else NpcDeepLdIqFeed.src2 (fst(s q)) u)=y).
 { unfold y. destruct (PipelineImmediateEval.immediate op);[|reflexivity].
   destruct (Reg eq_refl) as [Full Ok].
   pose proof (CsrPathIq.traced init env s t m q (GprIqLayout.arg u) Qq
     (fun v (V:(S t<=v<q)%nat)=>WbRobCommit.running _ _ _ _ (prefix _ _ _ _ v K ltac:(lia))
       (proj1 (Win v ltac:(lia)))) (GprIqGrant.select _ _ _ _ _ _ _ Qq Grant)) as Arr2.
   exact (PipelineImmediatePacket.immediate _ _ _ _ _ _ J (proj1 (proj1 (proj2 A))) Full Arr2 Ok). }
 destruct (PipelineImmediateDrive.drive_with init env s p q u _ _ a y l r op usepc Pp Q U Route Fire
   (fun v V=>proj1 (Hold v V)) Run Match Top Sent Mode Sbit Value Left
   (StqFastTypeQBHeldRelay.active _ _ _ _ _ H M X) Sel) as [Mask Output].
 split;[|destruct Output as (Wr&Dst&Output);split;[exact Wr|];split;[exact Dst|];exists a,y;exact (conj Values Output)]. unfold WbRobPacket.allowed. rewrite (WbRobCommit.running _ _ _ _ Pp Power),Clear. exact Mask.
Qed.
End PipelineFlexible.
