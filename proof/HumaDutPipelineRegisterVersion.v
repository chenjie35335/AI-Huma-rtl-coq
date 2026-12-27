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
From Huma Require Import HumaDutWbRobRetained HumaDutWbRobNonzero.
From Huma Require Import HumaDutRobDonePort.
From Huma Require Import HumaDutGprLastOp HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprOrigin HumaDutExAlu HumaDutStqWrite HumaDutLdEnable.

From Huma Require Import HumaDutCsrPathIqOperandMap HumaDutStqFastTypeQBDSample
 HumaDutStqFastTypeQBDVersion HumaDutPipelineVersion HumaDutPipelineRegisterReference
 HumaDutStqDataVersion HumaDutStqFastTypeRetire HumaDutGprPositive.
From Huma Require Import HumaDutWbRobOrdinary HumaDutEdge HumaDutRobDonePhysical.
Module PipelineRegisterVersion.
Import WbRobRetained WbRobNonzero PipelineRegisterReference.
Lemma packet start env s k i t m c :
 DutTrace.legal start env s (S k) ->
 Priority.event (env k) (env (S k)) (fst (s k)) i ->
 WbRobNonzero.allocated_lane s k (RobPhysical.index (fst (s k)) i) t m ->
 let z:=GprOrigin.source s k i in let x:=GprOriginMatch.insn z in
 LdEnable.trap (fst (s k))=false -> ExAlu.encoding x c -> z=WbRobOrdinary.packet s t m /\ StqWrite.cut (WbRobOrdinary.packet s t m) 8 1=0.
Proof.
 intros L E A z x T K.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I & V & _).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (Z:z<>0) by (intro X;pose proof (proj1 K) as O;unfold x in O;rewrite X in O;discriminate).
 pose proof (GprLastOp.allocated _ _ _ _ (RobPhysical.index (fst (s k)) i) _ _ P
    (proj1 (RobPort.coordinates _ _ V I)) A Z) as X.
 pose proof (StqFastTypeRetire.clean _ _ _ _ _ L I E T) as F.
 assert (Y:StqWrite.cut z 8 1=0) by exact (GprPositive.no_fault _ _ _ _ _ P I F).
 change (z=WbRobOrdinary.packet s t m) in X.
 rewrite <- X. exact (conj eq_refl Y).
Qed.
Lemma named init env s k i t m r p x b :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
 StqFastTypeQBDSample.sampling env s (S t) m r p ->
 StqFastTypeQBDVersion.read_at (fst(s p)) m (CsrPathIqOperandMap.src x b)=
 snd (version (fst(s k)) k i x b).
Proof.
 intros L E R A W.
 pose proof (proj1 (RobPhysical.event _ _ _ _ _ L E)) as I.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (proj1 W) as T. pose proof (proj1 (proj1 A)) as B.
 set (a:=CsrPathIqOperandMap.src x b).
 assert (Bound:0<=a<32).
 { unfold a,CsrPathIqOperandMap.src. destruct b;
   [exact (bitSlice_bounds 20 25 x)|exact (bitSlice_bounds 15 20 x)]. }
 assert (D:version (fst(s k)) k i x b=(if a=?0 then (k,0) else StqDataVersion.version (fst(s k)) k i a))
   by (destruct b;reflexivity).
 rewrite D. destruct (a=?0) eqn:Z.
 - apply Z.eqb_eq in Z. rewrite Z.
   exact (StqFastTypeQBDVersion.zero _ _ _ _ _ (prefix _ _ _ _ p K ltac:(lia)) ltac:(lia) (proj1 (proj1 (proj2 A)))).
 - apply Z.eqb_neq in Z.
   exact (PipelineVersion.read init env s k i a p m K E I (StqFastTypeQNoA.plain _ _ _ _ K R)
     ltac:(lia) (ex_intro _ t (ex_intro _ r (conj A W)))).
Qed.
End PipelineRegisterVersion.
