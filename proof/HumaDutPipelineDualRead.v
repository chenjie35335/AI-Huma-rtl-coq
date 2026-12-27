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
From Huma Require Import HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobCommit HumaDutLoadCore
 HumaDutReadZero.
From Huma Require Import HumaDutReadZero HumaDutPipelineDelivery HumaDutGprIqLayout.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprOrigin HumaDutBus.

From Huma Require Import HumaDutPipelineRegisterReference HumaDutStqDataVersion.
From Huma Require Import HumaDutWbRobOrdinary HumaDutEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutCsrPathIqOperandAlu HumaDutPipelineRegisterVersion
 HumaDutNpcDeepLdIqPrf HumaDutStqFastTypeQNoA HumaDutGuard.

From Huma Require Import HumaDutLdEnable HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldWideTime
 HumaDutCsrPathIqOperandSent HumaDutCsrPathIqOperandMap HumaDutCsrPathIqOperandMask
 HumaDutCsrPathIqSrcRead HumaDutCsrPathIqOperandIssue HumaDutAddMove.

From Huma Require Import HumaDutPipelineOperandGrant.

From Huma Require Import HumaDutPipelineHeldWake HumaDutPipelineHeldAge HumaDutNpcDeepLdIqAgLock
 HumaDutNpcDeepLdIqAgAnswer HumaDutStqFastTypeQBHeldTime HumaDutPipelineJoint
 HumaDutCsrPathIqOperandImmediate HumaDutCsrPathIqOperandImmSent HumaDutCsrPathIqOperandImmOp
 HumaDutStqFastTypeQBDVersion.
From Huma Require Import HumaDutPipelineCarryHistory HumaDutPipelineCarrySource HumaDutPipelineWakeSurvive HumaDutNpcDeepLdIqVersion.
From Huma Require Import HumaDutPipelineBusyDual HumaDutNpcDeepStaTlbBusyEffective
 HumaDutNpcDeepLdIqWakeLaunch HumaDutNpcDeepLdIqWakeRules HumaDutMatchExtract
 HumaDutNpcDeepLdIqWakeHistory HumaDutNpcDeepLdIqNetworks HumaDutPipelineStoreBoth
 HumaDutPipelineStoreWindow HumaDutPipelineWakeFind HumaDutPipelineIqRead.
Module PipelineDualRead.
Import LoadLogic ReadZero WbRobRetained WbRobNonzero PipelineRegisterReference.
Theorem read init env s k i t m u q b :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 (x mod 128=51 \/ x mod 128=19 /\ b=false) ->
 StqFastTypeQPlain.no_atomic s (S k) ->
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
 (u<6 /\ S q<k)%nat -> GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 let v:=version (fst(s k)) k i x b in 0<snd v<128 -> NpcDeepStaTlbBusyEffective.inputs env s t (snd v) q ->
 NpcDeepLdIqNetworks.read (fst(s q)) (snd v)=StqDataVersion.fetch s v.
Proof.
 intros L E R T0 x O N A [U J] G v V Req.
 assert (T:(S t<q)%nat) by (destruct G as (g&l&h&[T _]&_);lia).
 pose (a:=CsrPathIqOperandMap.src x b).
 assert (B:0<=a<32).
 { unfold a,CsrPathIqOperandMap.src. destruct b;[exact (bitSlice_bounds 20 25 x)|exact (bitSlice_bounds 15 20 x)]. }
 assert (H:v=(if a=?0 then (k,0) else StqDataVersion.version (fst(s k)) k i a))
   by (destruct b;reflexivity).
 destruct (a=?0) eqn:Z;[rewrite H in V;cbn in V;lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A))) as Win.
 pose proof (prefix _ _ _ _ q K ltac:(lia)) as Qq.
 assert (Run:forall v,(S t<=v<q)%nat -> flag (fst(s v)) PhysicalGuard.running=true).
 { intros vv VV. exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ vv K ltac:(lia)) (proj1 (Win vv ltac:(lia)))). }
 destruct (PipelineOperandGrant.packet _ _ _ _ _ _ _ L E A T0 ltac:(change (x mod 128<>0);destruct O;lia)) as [X F].

 pose proof (proj1 (proj1 (proj2 A))) as M.
 assert (Info:MatchExtract.cut (word (fst(s q)) (GprIqLayout.arg u)) (NpcDeepLdIqWakeHistory.en b) 1=1 /\
  MatchExtract.cut (word (fst(s q)) (GprIqLayout.arg u)) (NpcDeepLdIqWakeHistory.tagoff b) 7=snd v).
 {
 destruct O as [O|[O ->]].
 {
 assert (Op:GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128=51) by (rewrite <-X;exact O).
 destruct (CsrPathIqOperandAlu.issued _ _ _ _ _ _ _ Qq U (proj1 (proj2 A)) Run G Op F) as (r&h&W0&All).

 specialize (All b). cbv zeta in All. rewrite <-X in All. fold x in All.
 rewrite (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ x b L E R A W0) in All. fold v in All.

 pose proof (proj2 (proj2 (CsrPathIqSrcRead.issued _ _ _ _ _ _ _ Qq M Run G))) as [F1 F2].
 pose proof (CsrPathIqOperandMask.sent _ _ _ _ _ (prefix _ _ _ _ (S t) K ltac:(lia)) M) as Sent.
 pose proof (CsrPathIqOperandSent.both _ _ _ t _ (prefix _ _ _ _ t K ltac:(lia)) M Op F) as Dec.
 change (CsrPathIqOperandMask.decoded (WbRobOrdinary.packet s t m)=(1,1)) in Dec. rewrite Dec in Sent.
 split.
 - destruct b;[exact (eq_trans F2 (f_equal (@snd BinNums.Z BinNums.Z) Sent))|exact (eq_trans F1 (f_equal (@fst BinNums.Z BinNums.Z) Sent))].
 - pose proof (proj1 All) as Tag.
   unfold NpcDeepLdIqPrf.tag,NpcDeepLdIqPrf.part,pick,ReadZero.t in Tag.
   cbn [offset key] in Tag. rewrite (CsrPathIqOperandIssue.lane_id b u U) in Tag.
   destruct b;exact Tag.
 }
 assert (Op:GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128=19) by (rewrite <-X;exact O).
 destruct (CsrPathIqOperandImmediate.issued _ _ _ _ _ _ _ Qq U (proj1 (proj2 A)) Run G (or_introl Op) F) as (r&h&W0&Tag&_).
 rewrite <-X in Tag. fold x in Tag. unfold CsrPathIqOperandImmediate.register in Tag. rewrite O in Tag.
 change (NpcDeepLdIqPrf.tag (fst(s q)) false u=StqFastTypeQBDVersion.read_at (fst(s h)) m (CsrPathIqOperandMap.src x false)) in Tag.
 rewrite (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ x false L E R A W0) in Tag.
 change (NpcDeepLdIqPrf.tag (fst(s q)) false u=snd v) in Tag.

 pose proof (proj2 (proj2 (CsrPathIqSrcRead.issued _ _ _ _ _ _ _ Qq M Run G))) as [F1 F2].
 pose proof (CsrPathIqOperandMask.sent _ _ _ _ _ (prefix _ _ _ _ (S t) K ltac:(lia)) M) as Sent.
 pose proof (CsrPathIqOperandImmSent.both _ _ _ t _ (prefix _ _ _ _ t K ltac:(lia)) M (or_introl Op) F) as Dec.
 change (CsrPathIqOperandMask.decoded (WbRobOrdinary.packet s t m)=(Z.b2z (CsrPathIqOperandImmOp.live (GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128)),0)) in Dec.
 rewrite Op in Dec. rewrite Dec in Sent.
 split.
 - exact (eq_trans F1 (f_equal (@fst BinNums.Z BinNums.Z) Sent)).
 - unfold NpcDeepLdIqPrf.tag,NpcDeepLdIqPrf.part,pick,ReadZero.t in Tag.
   cbn [offset key] in Tag. rewrite (CsrPathIqOperandIssue.lane_id false u U) in Tag. exact Tag.

 }
 destruct Info as [En Tag].
 destruct (NpcDeepLdIqWakeLaunch.exposed _ _ _ _ _ _ _ b Qq M Run G En) as [Eq Resp].
 assert (Ex:PipelineBusyDual.exposed b s t m q).
 { unfold PipelineBusyDual.exposed. cbv zeta. rewrite <-Eq. exact Resp. }
 rewrite Tag in Eq. rewrite H in Req,Eq,V |- *.
 apply Z.eqb_neq in Z.
 exact (PipelineBusyDual.shared init env s k i t m q a x b L E
   (proj1 (RobPhysical.event _ _ _ _ _ L E)) N A ltac:(lia) eq_refl T Ex J V (eq_sym Eq) Req).
Qed.
Theorem effective init env s k i t m u q b :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s (S k) -> LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 (x mod 128=51 \/ x mod 128=19 /\ b=false) ->
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
 (u<6 /\ S q<k)%nat -> GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 PipelineStoreWindow.quiet s k ->
 let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 NpcDeepLdIqNetworks.read (fst(s q)) (snd v)=StqDataVersion.fetch s v.
Proof.
 intros L E N T x O A [U J] G C v V.
 refine (read init env s k i t m u q b L E _ T O (StqFastTypeQNoA.plain _ _ _ _ L N) A (conj U J) G V _).
 - intros p n B. apply N. lia.
 - pose proof (PipelineStoreWindow.both _ _ _ _ L t (snd v) q N C J) as Have.
   intros y w z H Y. apply (PipelineStoreBoth.resolve _ _ _ _ L N).
   + unfold PipelineWakeFind.stamp. destruct (z<?4)%nat;lia.
   + exact (Have y w z H Y).
Qed.
End PipelineDualRead.
