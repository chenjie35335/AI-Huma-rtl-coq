From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical HumaDutRobDonePort.
From Huma Require Import HumaDutPriority.
From Huma Require Import HumaDutMatchFtqLogic HumaDutStqWrite HumaDutWbRobOwned HumaDutWbRobOrdinary.
From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch.

From Huma Require Import HumaDutGprPositivePins.

From Huma Require Import HumaDutGprPositiveOp.

From Huma Require Import HumaDutGprPositiveReplay.

From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutWbRobNonzero.
From Huma Require Import HumaDutGprOpFlow HumaDutGprOpSelect HumaDutGprOpMux HumaDutGprLastOp
 HumaDutExAluGpr.
From Huma Require Import HumaDutGprOpSource HumaDutPipelineImmediateTrace HumaDutCsrPathFlow HumaDutCsrPathDispatch.
Module PipelineImmediateSource.
Import GprOpSource GprOpFlow PipelineImmediateTrace GprOpSelect.
Section SelectData.
Import CsrPathDispatch CsrPathFlow.
Lemma select d st i : observed d st -> (i<8)%nat -> word st (ren Kind i)=3 ->
 word st (id (send (pins i)))=word st (ren Imm i).
Proof.
 intros H I X.
 destruct (certify _ I) as (W&A&B&C&D&E&Y&Z0&_).
 pose proof (proj2 (PhysicalPc.get d st H _ _ _ _ W)) as R. change (rd d st (ren Kind i)=NativeStore.value 5 (word st (ren Kind i))) in R. rewrite X in R.
 set (p:=pins i) in *. fold p in C,Z0.
 assert (J:PhysicalGuard.read d st (id (jump p)) false).
 { apply (compute _ _ H _ _ _ _ _ _ A). unfold ev,op,node,RV.resize,RV.cast.
   cbn [evalExpr sfbits]. unfold rd in R. change (id (ty i)) with (ren Kind i). now rewrite R. }
 assert (K:PhysicalGuard.read d st (id (branch p)) false).
 { apply (compute _ _ H _ _ _ _ _ _ B). unfold ev,op,node,RV.resize,RV.cast.
   cbn [evalExpr sfbits]. unfold rd in R. change (id (ty i)) with (ren Kind i). now rewrite R. }
 assert (M:PhysicalGuard.read d st (id (lane p)) false).
 { apply (compute _ _ H _ _ _ _ _ _ C). unfold ev,join,op,node,RV.resize,RV.cast.
   cbn [evalExpr sfbits]. unfold PhysicalGuard.read in J,K. unfold rd in J,K. now rewrite J,K. }
 rewrite <-Y. exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ 32 _ _ _ _ _ _ Z0
   ltac:(lia) M (PhysicalPc.get _ _ H _ _ _ _ D) (PhysicalPc.get _ _ H _ _ _ _ E))).
Qed.

End SelectData.
Definition flags st i x a b := word st (alu i)=1 /\
 word st (ren Fn3 i)=fn x /\ word st (ren Fn7 i)=bitSlice x 25 32 /\ word st (ren WordOp i)=0 /\ word st (ren SrcImm i)=Z.b2z (imm_bit x) /\
 word st (ren SrcPC i)=Z.b2z b /\ word st (enable i)=1 /\ word st (tag i)=a.
Definition controls st i x a := flags st i x a (pc x) /\
 (supported x -> word st (id (CsrPathDispatch.send (CsrPathDispatch.pins i)))=imm x).
Lemma dispatched start env s t m :
 DutTrace.legal start env s (S t) -> (m<8)%nat ->
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 arithmetic x -> StqWrite.cut z 8 1=0 -> bitSlice x 7 12<>0 ->
 controls (fst (s (S t))) m x (WbRobOwned.rename s t m).
Proof.
 intros L I z x K F NZ.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (ExAluGpr.inputs _ _ _ _ L) as (a & J & R).
 assert (D:forall e,word (fst (s (S t))) (ren e m)=intended x e).
 { intros e. rewrite (pin _ _ _ _ _ H U I). exact (PipelineImmediateTrace.sent _ _ _ _ _ e P I K F). }
 destruct (metadata _ I) as [T [E Y]].
 pose proof (D Kind) as B. rewrite Y in B.
 pose proof (GprOpMux.select _ _ J _ R (each _ I) B) as A.
 assert (W:GprPositiveOp.writer (x mod 128)) by (destruct K as [K|[K _]];[|now left];right;destruct K as [Y0|[Y0|Y0]];rewrite Y0;cbn [GprPositivePins.codes In];auto).
 pose proof (proj2 (proj2 (GprPositiveReplay.sent _ _ _ _ _ P I W F))) as V.
 change (StqWrite.cut z 108 1=Z.b2z (negb (bitSlice x 7 12=?0))) in V. rewrite (proj2 (Z.eqb_neq _ _) NZ) in V.
 assert (EN:word (fst (s (S t))) (enable m)=1)
   by exact (eq_trans (Capture.capture _ _ _ H U _ _ _ E) V).
 assert (Val:supported x -> word (fst (s (S t))) (id (CsrPathDispatch.send (CsrPathDispatch.pins m)))=imm x).
 { intro R0. rewrite (select _ _ _ J I (D Kind)).
   destruct (CsrPathFlow.layout CsrPathFlow.Imm _ I) as (_&_&_&_&_&_&C).
   exact (eq_trans (Capture.capture _ _ _ H U _ _ _ C) (PipelineImmediateTrace.value _ _ _ _ _ P I R0 F)). }
 refine (conj _ Val). exact (conj A (conj (D Fn3) (conj (D Fn7) (conj (D WordOp)
   (conj (D SrcImm) (conj (D SrcPC)
   (conj EN (Capture.capture _ _ _ H U _ _ _ T)))))))).
Qed.
Theorem allocated start env s k i t m :
 DutTrace.legal start env s (S k) ->
 Priority.event (env k) (env (S k)) (fst (s k)) i ->
 WbRobNonzero.allocated_lane s k (RobPhysical.index (fst (s k)) i) t m ->
 let z:=GprOrigin.source s k i in let x:=GprOriginMatch.insn z in
 LdEnable.trap (fst (s k))=false -> arithmetic x -> bitSlice x 7 12<>0 ->
 controls (fst (s (S t))) m x (WbRobOwned.rename s t m).
Proof.
 intros L E A z x T K NZ.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I & V & _).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (Z:z<>0) by (intro X;pose proof K as O;unfold arithmetic,supported,x in O;rewrite X in O;destruct O as [[O|[O|O]]|[O _]];discriminate).
 pose proof (GprLastOp.allocated _ _ _ _ (RobPhysical.index (fst (s k)) i) _ _ P
    (proj1 (RobPort.coordinates _ _ V I)) A Z) as X.
 pose proof (StqFastTypeRetire.clean _ _ _ _ _ L I E T) as F.
 assert (Y:StqWrite.cut z 8 1=0) by exact (GprPositive.no_fault _ _ _ _ _ P I F).
 change (z=WbRobOrdinary.packet s t m) in X.
 destruct A as [[B _] [[M _] _]].
 unfold x. rewrite X. refine (dispatched _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia)) M _ _ _);
   rewrite <- X;assumption.
Qed.
End PipelineImmediateSource.
