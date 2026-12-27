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
From Huma Require Import HumaDutGprOpSource HumaDutGprOpIssue HumaDutGprOpIqPacket HumaDutGprIqGrant
 HumaDutGprIqHistory HumaDutWbRobOwned HumaDutWbRobOrigin HumaDutGprOrigin HumaDutExAlu
 HumaDutStqWrite HumaDutBus HumaDutLdEnable.
From Huma Require Import HumaDutNpcDeepLdIqAlu HumaDutNpcDeepLdIqTicket HumaDutNpcDeepLdIqSplit
 HumaDutStqFastTypeQBHeldCover HumaDutArbExec.

From Huma Require Import HumaDutNpcDeepLdIqDrive HumaDutNpcDeepLdIqFeed HumaDutGprLastAlu
 HumaDutPipelineRecovery HumaDutGprIqDispatch.

Module NpcDeepLdIqStall.
Import WbRob WbRobRetained WbRobNonzero LoadLogic ReadZero StqFastTypeQBHeldSelectAlu.
Definition data (s:nat->IFF) k p n :=
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, StqFastTypeQBHeldRelay.prior s p n u q ->
 NpcDeepLdIqFeed.src1 (fst(s q)) u=word (fst(s(S k))) 215200 /\
 NpcDeepLdIqFeed.src2 (fst(s q)) u=word (fst(s(S k))) 215215.
Definition issued (s:nat->IFF) k p n t m :=
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, StqFastTypeQBHeldRelay.prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 NpcDeepLdIqFeed.src1 (fst(s q)) u=word (fst(s(S k))) 215200 /\
 NpcDeepLdIqFeed.src2 (fst(s q)) u=word (fst(s(S k))) 215215.
Lemma produced init env s k i c t m p :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 ExAlu.encoding x c -> bitSlice x 7 12<>0 ->
 let n:=RobPhysical.index (fst(s k)) i in
 allocated_lane s k n t m -> (S(S t)<=p<k)%nat ->
 issued s k p n t m ->
 forall w l r,In (w,(l,r)) mapping -> enabled (fst(s p)) w=true -> rob_idx (fst(s p)) w=Z.of_nat n ->
 WbRobPacket.allowed (fst(s p)) w=true /\ WbRobPacket.writes (fst(s p)) w=true /\
 regtag (fst(s p)) w=WbRobOwned.rename s t m /\
 GprLastAlu.execution (fst(s p)) c (word (fst(s(S k))) 215200) (word (fst(s(S k))) 215215) (id (ArbExec.result r)).
Proof.
 intros L E R T x O NZ n A P D w l r M X Z.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ K R) as B.
 destruct (PipelineRecovery.ticket _ _ _ _ K B) as [Launch Guard].
 pose proof (StqFastTypeQBHeldCover.maintained NpcDeepLdIqTicket.circuit init env s k K B
  (FrontRetired.pending _ _ _ _ K B) Launch Guard) as History.
 destruct (StqFastTypeQBHeldRelay.lookup _ _ _ M) as (u&U&->&Route).
 assert (N:(n<128)%nat) by (destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_);exact(proj1(RobPort.coordinates _ _ V I))).
 destruct (History p n u ltac:(lia) N U X Z) as (q&CT&[(Q&F&Tag&Run) _]&_&_&Em).
 destruct (NpcDeepLdIqAlu.fired init env s k i t m p q u c L E A T O NZ ltac:(lia) ltac:(lia) Em Run) as (Birth&Fire).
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

 pose proof (GprOpSource.allocated _ _ _ _ _ _ _ _ L E A T O NZ) as Ctrl.
 destruct Em as (_&_&_&_&Fresh&_).
 destruct (CsrPathRowIssue.identify _ _ _ k q n u K ltac:(lia) N U F Tag Fresh
   (fun v V=>proj2 (proj2 (proj1 A)) v ltac:(lia))) as (b&h&A0&o&[W [Y G]]&Placed).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ K A0 A) as [-> ->].
 assert (I0:GprIqDispatch.route s t m q (GprIqLayout.arg u)).
 { exists o,u. exact (conj W (conj U (conj eq_refl (conj Placed G)))). }
 pose proof (GprIqDispatch.select _ _ _ _ _ _ _ K A
    (GprLastOp.ordinary _ _ _ _ _ _ _ L E A (proj1 O)) _ _ I0) as Grant.
 destruct (Values _ Delay Grant) as [Left Right].
 destruct Delay as (_&_&_&_&Hold&_).
 assert (Sent:GprOpIssue.forwarded (NpcDeepLdIqFeed.packet (fst(s q)) u) (fst(s(S t))) m).
 {
 pose proof (GprIqHistory.arrived init env s t m q (GprIqLayout.arg u) Qq
   (fun v (V:(S t<=v<q)%nat)=>WbRobCommit.running _ _ _ _ (prefix _ _ _ _ v K ltac:(lia))
     (proj1 (Win v ltac:(lia)))) (GprIqGrant.select _ _ _ _ _ _ _ Qq Grant)) as Arr.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) K ltac:(lia))) as [e J].
 assert (Bound:0<=WbRobOwned.rename s t m<2^7).
 { unfold WbRobOwned.rename,WbRobOrigin.tag,StqWrite.cut. exact (bitSlice_bounds 161 (161+7) _). }
 exact (GprOpIqPacket.transfer _ _ _ _ _ _ J (proj1 (proj1 (proj2 A))) Bound Ctrl Arr). }
 destruct (NpcDeepLdIqDrive.drive init env s p q u _ _ c _ _ l r Pp Q U Route Fire
   (fun v V=>proj1 (Hold v V)) Run Sent _ Ctrl Left Right
   (StqFastTypeQBHeldRelay.active _ _ _ _ _ H M X) Sel) as [Mask Output].
 split;[|exact Output]. unfold WbRobPacket.allowed. rewrite (WbRobCommit.running _ _ _ _ Pp Power),Clear. exact Mask.
Qed.
End NpcDeepLdIqStall.
