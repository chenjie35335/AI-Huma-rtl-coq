From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical HumaDutWbRobGeneration
 HumaDutCsrPathIqOrdered.
Import WbRobRetained CsrPathIqOrdered.
From Huma Require Import HumaDutCsrPathCompletion.
From Huma Require Import HumaDutWbRobOrdinary HumaDutEdge HumaDutStqFastTypeQPlain HumaDutStqWrite.

From Huma Require Import HumaDutCsrPathPendingOwner HumaDutRobFlags HumaDutPriority HumaDutBus.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedMem HumaDutNpcDeepLdIqMemory HumaDutLdOwnerOrigin
 HumaDutGprOpFlow HumaDutGprOpSource HumaDutGprOrigin HumaDutGprLastOp HumaDutSqNextReplay
 HumaDutStqFastTypeLink HumaDutStqWrite HumaDutWbRobOrdinary.
Module CsrPathIqPairMemory.
Lemma wired st m:(m<8)%nat -> LdOwnerOrigin.kind_at st m=Bus.word st (GprOpFlow.ren GprOpFlow.Kind m).
Proof. intro I. do 8 (destruct m;[reflexivity|]);lia. Qed.
Lemma integer_only init env s k i t m j:
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let n:=RobPhysical.index old i in
 Priority.event (env k) (env (S k)) old i -> RobFlags.kind old i=7 ->
 WbRobGeneration.origin env s k n t m -> (S(S t)<=j<k)%nat ->
 StqFastTypeQPlain.no_atomic s k -> CsrPathPendingOwner.integer_only (fst(s j)) n.
Proof.
 intros L old n E K O J No a z NZ Mem. pose proof (DutEdge.previous _ _ _ _ L) as U.
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I _].
 pose proof (proj1 (proj2 (WbRobGeneration.held _ _ _ _ _ _ O))) as N.
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ U O)) as A.
 assert (D:StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=7).
 { assert (M:StqFastTypeLink.kind (GprOrigin.source s k i)=7).
   { pose proof (proj1 (proj2 (SqNextReplay.event _ _ _ _ _ L E))) as W.
     destruct k as [|k];[lia|]. rewrite <- (StqFastTypeLink.selected _ _ _ _ _ U I),<-W. exact K. }
   assert (Y:GprOrigin.replay s k n<>0).
   { change (GprOrigin.source s k i<>0). intro Z0. rewrite Z0 in M. discriminate. }
   rewrite <- (GprLastOp.allocated _ _ _ _ _ _ _ U N A Y). exact M. }
 pose proof (prefix _ _ _ _ j U ltac:(lia)) as Lj.
 assert (B:WbRobGeneration.origin env s j n t m)
    by exact (conj (truncate env s (S t) j k n ltac:(lia) (proj1 O)) (proj2 O)).
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ Lj B)) as Y.
 pose proof (proj1 (proj2 (proj1 O)) j ltac:(lia)) as [R _].
 pose proof (NpcDeepLdIqMemory.kind init env s j n t m (prefix _ _ _ _ (S j) U ltac:(lia))
    Y N ltac:(intros x b H;apply No;lia) R (StqFastTypeQBHeldSeedMem.trace _ _ _ _ _ _ _ Lj Mem)) as Z.
 pose proof (proj1 (proj1 (proj2 O))) as M.
 destruct (DutEdge.at_edge _ _ _ _ (prefix _ _ _ _ (S t) U ltac:(lia))) as [d [H V]].
 pose proof (GprOpSource.pin _ _ _ _ GprOpFlow.Kind H V M) as Q.
 change (Bus.word (fst(s(S t))) (GprOpFlow.ren GprOpFlow.Kind m)=StqWrite.cut (WbRobOrdinary.packet s t m) 109 5) in Q.
 cbv zeta in Z. rewrite (wired _ _ M),Q,D in Z. lia.
Qed.
End CsrPathIqPairMemory.
