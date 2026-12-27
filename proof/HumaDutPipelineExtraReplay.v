From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutPriority HumaDutEdge HumaDutGprOrigin HumaDutLdEnable
 HumaDutStqFastTypeQNoA HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.

#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRobNonzero HumaDutWbRobTransition HumaDutPrf.
From Huma Require Import HumaDutPipelineDelivery HumaDutPipelineJoint HumaDutGprLastPath
 HumaDutRobDonePort.
From Huma Require Import HumaDutGprLastOp HumaDutGprIqFire HumaDutWbRobOrdinary
 HumaDutNpcDeepLdIqReturn HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprOrigin HumaDutExAlu HumaDutLdEnable.
From Huma Require Import HumaDutPipelinePending.

From Huma Require Import HumaDutGprLastTrace.

From Huma Require Import HumaDutNpcDeepLdIqStall.

From Huma Require Import HumaDutPipelineLastHit HumaDutPipelineLsu.
From Huma Require Import HumaDutWbRobRetained HumaDutPipelineAluEffect HumaDutGprLast HumaDutGprLastAlu
 HumaDutArbReplay HumaDutArbResults HumaDutArbInteger HumaDutArbExec HumaDutWbRobExclusive HumaDutFrame.
From Huma Require Import HumaDutPipelineFlexible HumaDutPipelineOperands HumaDutPipelineResult
 HumaDutPipelineImmediateEval HumaDutPipelineImmediateOp HumaDutPipelineImmediateTrace
 HumaDutPipelineImmediateSource HumaDutBus HumaDutExAluGpr HumaDutWbRob HumaDutReadZero
 HumaDutShiftExecution HumaDutCompareExecution HumaDutExCompare HumaDutShiftRef HumaDutStatusBits.
Module PipelineExtraReplay.
Import Frame Bus PipelineImmediateEval PipelineImmediateTrace.
Lemma merge init env s k i target (rel:State->Z->Prop):
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 LdEnable.trap (fst(s k))=false ->
 Prf.preg (fst(s k)) i<>0 -> PipelineResult.data s k i rel ->
 (forall d st z,observed d st -> Bus.routed d st -> rel st z -> word st z=target) ->
 ArbReplay.read s k i=target.
Proof.
 intros L E T Tag D Exec.
 destruct D as [_ [Delivery Selected]].
 destruct (GprLast.final _ _ _ _ _ L E (proj1 (proj1 (orb_false_iff _ _) T)) Tag Delivery)
   as (t&m&p&j&A&P&C&J&Rec&Eq).
 rewrite Eq. apply GprLastAlu.merge;[exact (proj1 (proj2 J))|]. intros z Member.
 destruct (WbRobExclusive.from_lane _ _ _ _ z Member) as (l&r&M&Hit&->).
 pose proof (proj1 J) as JK.
 destruct (ExAluGpr.inputs _ _ _ _ (WbRobRetained.prefix _ _ _ _ j (DutEdge.previous _ _ _ _ L) ltac:(lia))) as (d&H&I).
 rewrite <- (ArbInteger.selected _ _ H r),<- (ArbExec.path _ _ _ _ H
    (GprLastAlu.linked _ _ _ _ ArbExec.routes_checked M)).
 exact (Exec _ _ _ H I (Selected t m p j A P C J Rec l r M Hit)).
Qed.
Theorem replay init env s k i op (rel:Z->Z->Prop) (f:Z->Z->Z):
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 x mod 128=51 -> bitSlice x 25 32<>1 -> immediate op=false ->
 bitSlice x 12 15=func op -> top op (bitSlice x 25 32) ->
 bitSlice x 7 12<>0 -> Prf.preg (fst(s k)) i<>0 -> PipelineOperands.grants rel s k i ->
 (forall d st a b z,observed d st -> Bus.routed d st ->
   PipelineImmediateOp.execution op st false a b z -> word st z=f a b) ->
 (forall a b,rel a b -> f a b=0) ->
 let st:=fst(s(S k)) in ArbReplay.read s k i=f (word st 215200) (word st 215215).
Proof.
 intros L E R T x O Alt Mode F Top NZ Tag Sup Exec Zero st.
 assert (Pc:pc x=false) by (unfold pc;now rewrite O).
 assert (Bit:imm_bit x=immediate op) by (unfold imm_bit;now rewrite O,Mode).
 assert (Match:PipelineImmediateOp.matches op x) by (unfold PipelineImmediateOp.matches,fn;rewrite O;exact F).
 set (both:=fun a b=>rel a b /\ rel (word st 215200) (word st 215215)).
 assert (D:PipelineResult.data s k i (fun v z=>exists a b,both a b /\ PipelineImmediateOp.execution op v false a b z)).
 { refine (PipelineResult.run _ _ _ _ _ _ L E R Tag
     (fun t m A=>GprLastOp.ordinary _ _ _ _ _ _ _ L E A O) _).
   intros t m A p P C.
   pose proof (proj1 (PipelineImmediateSource.allocated _ _ _ _ _ _ _ L E A T (or_intror (conj O Alt)) NZ)) as Ctrl.
   fold x in Ctrl. rewrite Pc in Ctrl.
   refine (PipelineFlexible.forward init env s k i t m p both op x false L E R Bit Match Top
     (fun _=>eq_refl) (GprLastOp.ordinary _ _ _ _ _ _ _ L E A O) Ctrl A P _ eq_refl _).
   - rewrite Mode. exact (Sup t m A p P C).
   - rewrite Mode. discriminate. }
 refine (merge _ _ _ _ _ _ _ L E T Tag D _).
 intros d v z H I (a&b&[B U]&X).
 rewrite (Exec _ _ _ _ _ H I X),(Zero _ _ B),(Zero _ _ U). reflexivity.
Qed.
From Huma Require Import HumaDutPipelineImmediateOrdinary HumaDutMoveRoute HumaDutNpcDeepLdIqFeed HumaDutPc.
Theorem constant_imm init env s k i op target:
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 x mod 128=19 -> immediate op=true -> bitSlice x 12 15=func op ->
 top op (bitSlice x 25 32) -> bitSlice x 7 12<>0 -> Prf.preg (fst(s k)) i<>0 ->
 MoveRoute.marker s k i<>1 ->
 (forall d v a z,observed d v -> Bus.routed d v -> 0<=a<2^32 ->
   PipelineImmediateOp.execution op v false a (imm x) z -> word v z=target) ->
 ArbReplay.read s k i=target.
Proof.
 intros L E R T x O Mode F Top NZ Tag No Exec.
 assert (Pc:pc x=false) by (unfold pc;now rewrite O).
 assert (Bit:imm_bit x=immediate op) by (unfold imm_bit;now rewrite O,Mode).
 assert (Match:PipelineImmediateOp.matches op x) by (unfold PipelineImmediateOp.matches,fn;rewrite O;exact F).
 set (rel:=fun a b=>0<=a<2^32 /\ b=imm x).
 refine (merge _ _ _ _ _ _ (fun v z=>exists a b,rel a b /\ PipelineImmediateOp.execution op v false a b z)
   L E T Tag (PipelineResult.run _ _ _ _ _ _ L E R Tag
   (fun t m A=>PipelineImmediateOrdinary.ordinary _ _ _ _ _ _ _ L E A T (or_introl O) (fun _=>No)) _) _).
 - intros t m A p P C.
   pose proof (PipelineImmediateSource.allocated _ _ _ _ _ _ _ L E A T (or_introl (or_introl O)) NZ) as Full.
   pose proof (proj1 Full) as Ctrl. fold x in Ctrl. rewrite Pc in Ctrl.
   refine (PipelineFlexible.forward init env s k i t m p rel op x false L E R Bit Match Top
     (fun _=>eq_refl) (PipelineImmediateOrdinary.ordinary _ _ _ _ _ _ _ L E A T (or_introl O) (fun _=>No))
     Ctrl A P _ eq_refl (fun _=>conj Full (or_introl O))).
   intros u U En Y q Q G. unfold rel. rewrite Mode. split;[|reflexivity].
   pose proof (proj1 Q) as J.
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ q (DutEdge.previous _ _ _ _ L) ltac:(lia))) as [d H].
   destruct (NpcDeepLdIqFeed.cert _ U) as (_&_&_&_&B&_).
   exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ B)).
 - intros d v z H I (a&b&[B ->]&X). exact (Exec _ _ _ _ H I B X).
Qed.
End PipelineExtraReplay.
