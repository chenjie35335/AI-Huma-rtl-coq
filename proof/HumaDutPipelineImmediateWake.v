From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutBus HumaDutPriority HumaDutEdge HumaDutGprOrigin
 HumaDutStqFastTypeQNoA HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobCommit
 HumaDutLoadCore HumaDutReadZero.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutReadZero HumaDutPipelineDelivery HumaDutGprIqLayout.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprOrigin HumaDutBus.

From Huma Require Import HumaDutStqDataVersion.
From Huma Require Import HumaDutWbRobOrdinary HumaDutEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutPipelineRegisterVersion HumaDutNpcDeepLdIqPrf HumaDutWbRobTransition
 HumaDutStqFastTypeQNoA HumaDutGuard.
From Huma Require Import HumaDutLdEnable HumaDutStqFastTypeQBHeldSeedOnce
 HumaDutStqFastTypeQBHeldWideTime HumaDutCsrPathIqOperandMap HumaDutCsrPathIqOperandMask
 HumaDutCsrPathIqSrcRead HumaDutCsrPathIqOperandIssue HumaDutNpcDeepLdIqWakeRead HumaDutAddMove
 HumaDutNpcDeepLdIqFetch.

From Huma Require Import HumaDutPipelineOperandGrant HumaDutCsrPathIqOperandImmSent HumaDutCsrPathIqOperandImmediate
 HumaDutCsrPathIqOperandImmOp HumaDutStqFastTypeQBDVersion.
From Huma Require Import HumaDutNpcDeepLdIqBusyWindow.
From Huma Require Import HumaDutNpcDeepLdIqWakeAccount.
From Huma Require Import HumaDutNpcDeepLdIqLsuStable.
Module PipelineImmediateWake.
Import LoadLogic ReadZero WbRob WbRobRetained WbRobNonzero WbRobTransition
 StqFastTypeQBHeldSelectAlu.
Definition inputs (s:nat->IFF) k i x :=
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m,allocated_lane s k n t m ->
 forall p,(S(S t)<=p<k)%nat -> clears s p n ->
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, StqFastTypeQBHeldRelay.prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 let v:=AddMove.version (fst(s k)) k i x in 0<snd v<128 ->
 NpcDeepLdIqBusyWindow.condition s k i x t q false (snd v) \/
 (NpcDeepLdIqBusyWindow.current s k /\ NpcDeepLdIqLsuStable.stable s (S t) q (snd v) (fst v)).

Theorem read init env s k i :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 x mod 128=19 -> inputs s k i x ->
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m,allocated_lane s k n t m ->
 forall p,(S(S t)<=p<k)%nat -> clears s p n ->
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, StqFastTypeQBHeldRelay.prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 PipelineOperandGrant.available s k i q x.
Proof.
 intros L E R T0 x O D n t m A p P Cl u U En Y q Q G. unfold PipelineOperandGrant.available. set (v:=AddMove.version (fst(s k)) k i x). intro V.
 pose proof (proj1 Q) as J.
 assert (T:(S t<q)%nat) by (destruct G as (g&l&h&[T _]&_);lia).
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A))) as Win.

 pose (a:=bitSlice x 15 20).
 assert (B:0<=a<32) by exact (bitSlice_bounds 15 20 x).
 assert (H:v=(if a=?0 then (k,0) else StqDataVersion.version (fst(s k)) k i a)) by reflexivity.

 destruct (a=?0) eqn:Z;[rewrite H in V;cbn in V;lia|].
 apply Z.eqb_neq in Z.
 destruct (D t m A p P Cl u U En Y q Q G V) as [C|[C X0]].
 2:{ pose proof (NpcDeepLdIqBusyWindow.extend _ _ _ _ L R C) as N.
     pose proof (AddMove.bounded (fst(s k)) k i a) as Time.
     fold v in X0. rewrite H in V,X0 |- *.
     exact (NpcDeepLdIqLsuStable.read init env s k i t m q a L E (proj1 (RobPhysical.event _ _ _ _ _ L E))
        N A ltac:(lia) T ltac:(lia) V X0). }
 destruct (NpcDeepLdIqBusyWindow.source init env s k i x t m u q false L E R A ltac:(lia)
     G V C) as [N [W X0]].
 change (StqFastTypeQBHeldSeedOnce.pending s q (snd v) \/
    forall h,(S t<=h<q)%nat -> NpcDeepLdIqWakeAccount.response s (S t) (snd v) h q) in X0.
 change (StqFastTypeQBHeldWideTime.pressure s q (snd v) (fst v)) in W.
 rewrite H in V |- *. fold v in W,X0. rewrite H in W,X0.
 pose proof (AddMove.bounded (fst(s k)) k i a) as Time.

 destruct X0 as [Z0|Z0].
 { exact (NpcDeepLdIqFetch.read init env s k i t m q a L E (proj1 (RobPhysical.event _ _ _ _ _ L E))
   N A ltac:(lia) T ltac:(lia) V W Z0). }
 pose proof (prefix _ _ _ _ q K ltac:(lia)) as Qq.
 assert (Run:forall v,(S t<=v<q)%nat -> flag (fst(s v)) PhysicalGuard.running=true).
 { intros vv VV. exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ vv K ltac:(lia)) (proj1 (Win vv ltac:(lia)))). }
 destruct (PipelineOperandGrant.packet _ _ _ _ _ _ _ L E A T0 ltac:(change (x mod 128<>0);lia)) as [X F].
 assert (Op:GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128=19) by (rewrite <-X;exact O).
 destruct (CsrPathIqOperandImmediate.issued _ _ _ _ _ _ _ Qq U (proj1 (proj2 A)) Run G (or_introl Op) F) as (r&h&W0&Tag&_).
 rewrite <-X in Tag. fold x in Tag. unfold CsrPathIqOperandImmediate.register in Tag. rewrite O in Tag.
 change (NpcDeepLdIqPrf.tag (fst(s q)) false u=StqFastTypeQBDVersion.read_at (fst(s h)) m (CsrPathIqOperandMap.src x false)) in Tag.
 rewrite (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ x false L E R A W0) in Tag.
 change (NpcDeepLdIqPrf.tag (fst(s q)) false u=snd v) in Tag. rewrite H in Tag.
 pose proof (proj1 (proj1 (proj2 A))) as M.
 pose proof (proj2 (proj2 (CsrPathIqSrcRead.issued _ _ _ _ _ _ _ Qq M Run G))) as [F1 F2].
 pose proof (CsrPathIqOperandMask.sent _ _ _ _ _ (prefix _ _ _ _ (S t) K ltac:(lia)) M) as Sent.
 pose proof (CsrPathIqOperandImmSent.both _ _ _ t _ (prefix _ _ _ _ t K ltac:(lia)) M (or_introl Op) F) as Dec.
 change (CsrPathIqOperandMask.decoded (WbRobOrdinary.packet s t m)=(Z.b2z (CsrPathIqOperandImmOp.live (GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128)),0)) in Dec.
 rewrite Op in Dec. rewrite Dec in Sent.
 refine (NpcDeepLdIqWakeRead.read init env s k i t m q a (GprIqLayout.arg u) false L E
    (proj1 (RobPhysical.event _ _ _ _ _ L E)) N A ltac:(lia) G _ _ ltac:(lia) V W Z0).
 - exact (eq_trans F1 (f_equal (@fst BinNums.Z BinNums.Z) Sent)).
 - unfold NpcDeepLdIqPrf.tag,NpcDeepLdIqPrf.part,pick,ReadZero.t in Tag.
   cbn [offset key] in Tag. rewrite (CsrPathIqOperandIssue.lane_id false u U) in Tag. exact Tag.
Qed.
End PipelineImmediateWake.
