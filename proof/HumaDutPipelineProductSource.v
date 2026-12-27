From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.
Import Bus.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical HumaDutRobDonePort.
From Huma Require Import HumaDutPriority.
From Huma Require Import HumaDutStqWrite HumaDutWbRobOwned HumaDutWbRobOrdinary.
From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch.

From Huma Require Import HumaDutGprPositiveOp.

From Huma Require Import HumaDutGprPositiveReplay.

From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutWbRobNonzero.
From Huma Require Import HumaDutGprOpFlow HumaDutGprOpSelect HumaDutGprLastOp HumaDutExAluGpr.
From Huma Require Import HumaDutGprOpSource HumaDutPipelineProductTrace.
From Huma Require Import HumaDutPipelineProductMux.
Module PipelineProductSource.
Import GprOpSource GprOpFlow PipelineProductTrace GprOpSelect.
Definition controls st i x a := word st (alu i)=code_of x /\
 word st (ren Fn3 i)=bitSlice x 12 15 /\ word st (ren WordOp i)=0 /\
 word st (enable i)=1 /\ word st (tag i)=a.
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
 { intros e. rewrite (pin _ _ _ _ _ H U I). exact (PipelineProductTrace.sent _ _ _ _ _ e P I K F). }
 destruct (metadata _ I) as [T [E Y]].
 pose proof (D Kind) as B. rewrite Y in B.
 pose proof (PipelineProductMux.select (mode x) _ _ J _ R (each _ I) B) as A.
 assert (W:GprPositiveOp.writer (x mod 128)) by (left;exact (proj1 K)).
 pose proof (proj2 (proj2 (GprPositiveReplay.sent _ _ _ _ _ P I W F))) as V.
 change (StqWrite.cut z 108 1=Z.b2z (negb (bitSlice x 7 12=?0))) in V. rewrite (proj2 (Z.eqb_neq _ _) NZ) in V.
 assert (EN:word (fst (s (S t))) (enable m)=1)
   by exact (eq_trans (Capture.capture _ _ _ H U _ _ _ E) V).
 exact (conj A (conj (D Fn3) (conj (D WordOp) (conj EN (Capture.capture _ _ _ H U _ _ _ T))))).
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
 assert (Z:z<>0) by (intro X;pose proof K as O;unfold arithmetic,x in O;rewrite X in O;destruct O as [O _];discriminate).
 pose proof (GprLastOp.allocated _ _ _ _ (RobPhysical.index (fst (s k)) i) _ _ P
    (proj1 (RobPort.coordinates _ _ V I)) A Z) as X.
 pose proof (StqFastTypeRetire.clean _ _ _ _ _ L I E T) as F.
 assert (Y:StqWrite.cut z 8 1=0) by exact (GprPositive.no_fault _ _ _ _ _ P I F).
 change (z=WbRobOrdinary.packet s t m) in X.
 destruct A as [[B _] [[M _] _]].
 unfold x. rewrite X. refine (dispatched _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia)) M _ _ _);
   rewrite <- X;assumption.
Qed.
End PipelineProductSource.
