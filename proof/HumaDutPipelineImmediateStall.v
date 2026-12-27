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
Module PipelineImmediateStall.
Import PipelineImmediateTrace.
Import WbRob WbRobRetained WbRobNonzero LoadLogic ReadZero StqFastTypeQBHeldSelectAlu.
Definition issued (s:nat->IFF) p n t m x a :=
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, StqFastTypeQBHeldRelay.prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 (if pc x then word (fst(s q)) (PipelineImmediateLatch.insn_pc u) else NpcDeepLdIqFeed.src1 (fst(s q)) u)=a.
Definition supplied (s:nat->IFF) p n t m op x y :=
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, StqFastTypeQBHeldRelay.prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 (if PipelineImmediateEval.immediate op then imm x else NpcDeepLdIqFeed.src2 (fst(s q)) u)=y.
Lemma any init env s k i t m :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
 LdEnable.trap (fst (s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 arithmetic x -> (x mod 128=19 -> MoveRoute.marker s k i<>1) -> WbRobOrdinary.ordinary s t m.
Proof.
 intros L E A T x [O|[O _]] No.
 - exact (PipelineImmediateOrdinary.ordinary _ _ _ _ _ _ _ L E A T O No).
 - exact (GprLastOp.ordinary _ _ _ _ _ _ _ L E A O).
Qed.
Lemma forward init env s k i t m p a op y x (usepc:bool) :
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
 (PipelineImmediateSource.controls (fst(s(S t))) m x (WbRobOwned.rename s t m) ->
    supported x -> StatusBits.field (NpcDeepLdIqFeed.packet (fst(s q)) u) 75 32=imm x) ->
 (if usepc then word (fst(s q)) (PipelineImmediateLatch.insn_pc u) else NpcDeepLdIqFeed.src1 (fst(s q)) u)=a /\
 (if PipelineImmediateEval.immediate op then StatusBits.field (NpcDeepLdIqFeed.packet (fst(s q)) u) 75 32
  else NpcDeepLdIqFeed.src2 (fst(s q)) u)=y) ->
 forall w l r,In (w,(l,r)) mapping -> enabled (fst(s p)) w=true -> rob_idx (fst(s p)) w=Z.of_nat n ->
 WbRobPacket.allowed (fst(s p)) w=true /\ WbRobPacket.writes (fst(s p)) w=true /\
 regtag (fst(s p)) w=WbRobOwned.rename s t m /\
 PipelineImmediateOp.execution op (fst(s p)) usepc a y (id (ArbExec.result r)).
Proof.
 intros L E R Sbit Match Top Mode Ord Ctrl n A P D w l r M X Z.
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
 pose proof (CsrPathIq.traced init env s t m q (GprIqLayout.arg u) Qq
   (fun v (V:(S t<=v<q)%nat)=>WbRobCommit.running _ _ _ _ (prefix _ _ _ _ v K ltac:(lia))
     (proj1 (Win v ltac:(lia)))) (GprIqGrant.select _ _ _ _ _ _ _ Qq Grant)) as Arr2.
 destruct (Values (fun Full=>PipelineImmediatePacket.immediate _ _ _ _ _ _ J
   (proj1 (proj1 (proj2 A))) Full Arr2)) as [Left Value].
 destruct (PipelineImmediateDrive.drive_with init env s p q u _ _ a y l r op usepc Pp Q U Route Fire
   (fun v V=>proj1 (Hold v V)) Run Match Top Sent Mode Sbit Value Left
   (StqFastTypeQBHeldRelay.active _ _ _ _ _ H M X) Sel) as [Mask Output].
 split;[|exact Output]. unfold WbRobPacket.allowed. rewrite (WbRobCommit.running _ _ _ _ Pp Power),Clear. exact Mask.
Qed.
Lemma produced init env s k i t m p a op y :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 arithmetic x -> imm_bit x=PipelineImmediateEval.immediate op -> PipelineImmediateOp.matches op x -> PipelineImmediateEval.top op (bitSlice x 25 32) -> (x mod 128=19 -> MoveRoute.marker s k i<>1) -> bitSlice x 7 12<>0 ->
 let n:=RobPhysical.index (fst(s k)) i in
 allocated_lane s k n t m -> (S(S t)<=p<k)%nat ->
 issued s p n t m x a -> supplied s p n t m op x y ->
 forall w l r,In (w,(l,r)) mapping -> enabled (fst(s p)) w=true -> rob_idx (fst(s p)) w=Z.of_nat n ->
 WbRobPacket.allowed (fst(s p)) w=true /\ WbRobPacket.writes (fst(s p)) w=true /\
 regtag (fst(s p)) w=WbRobOwned.rename s t m /\
 PipelineImmediateOp.execution op (fst(s p)) (pc x) a y (id (ArbExec.result r)).
Proof.
 intros L E R T x O Sbit Match Top No NZ n A P D Sup.
 pose proof (PipelineImmediateSource.allocated _ _ _ _ _ _ _ L E A T O NZ) as Ctrl.
 refine (forward init env s k i t m p a op y x (pc x) L E R Sbit Match Top
   (PipelineImmediateOp.pc op x Match) (any _ _ _ _ _ _ _ L E A T O No) (proj1 Ctrl) A P _).
 intros u U X Z q Delay Grant VI. split;[exact (D u U X Z q Delay Grant)|].
 pose proof (Sup u U X Z q Delay Grant) as Right.
 destruct (PipelineImmediateEval.immediate op);[|exact Right]. rewrite <-Right. apply (VI Ctrl).
 destruct O as [O|[O _]];[exact O|unfold imm_bit in Sbit;rewrite O in Sbit;discriminate].
Qed.
End PipelineImmediateStall.
