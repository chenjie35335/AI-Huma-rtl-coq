From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutRetire.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical HumaDutRobDonePort.
From Huma Require Import HumaDutRobFlags HumaDutPriority.
From Huma Require Import HumaDutWbRobOrdinary.
From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch.

From Huma Require Import HumaDutGprOriginCommit.

From Huma Require Import HumaDutCsrPathLink.

From Huma Require Import HumaDutGprLastOp HumaDutSqNextReplay HumaDutStqFastTypeLink
 HumaDutGprIqGrant HumaDutCsrPathRequest HumaDutCsrPathWindow HumaDutCsrNormalSlotMux
 HumaDutCsrNormalSlotHistory.
From Huma Require Import HumaDutCsrNormalBuffer HumaDutCsrPathAllocation HumaDutCsrPathIqZeroIssue
 HumaDutCsrPathPrf HumaDutCsrPathSource HumaDutCsrPathRs1.
Module CsrPathIqZeroRetire.
Import WbRobRetained CsrPathLink CsrPathRequest CsrPathAllocation.
Theorem blank start env s k i h :
 DutTrace.legal start env s (S k) -> let old:=fst (s k) in
 Priority.event (env k) (env (S k)) old i ->
 RobFlags.kind old i=7 -> CsrPathLink.relevant s h k ->
 CsrPathAllocation.origin s k old i ->
 bitSlice (instruction s k old i) 15 20=0 ->
 CsrPathPrf.skip (CsrPathLink.src s h)=true.
Proof.
 intros L old E K V O Zero.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I & Cursor & _).
 set (n:=RobPhysical.index old i).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (J:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ Cursor I)).
 assert (B:StqFastTypeLink.kind (GprOrigin.source s k i)=7).
 { pose proof (proj1 (proj2 (SqNextReplay.event _ _ _ _ _ L E))) as U.
   destruct k as [|k].
   - destruct E as [_ [Reset _]]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & Y & _).
     discriminate (Retire.unique _ _ _ _ _ Reset Y).
   - rewrite <- (StqFastTypeLink.selected _ _ _ _ _ P I),<- U. exact K. }
 assert (NZ:GprOrigin.replay s k n<>0).
 { change (GprOrigin.source s k i<>0). intro Y. rewrite Y in B. discriminate. }
 pose proof (GprOriginCommit.dispatched _ _ _ _ _ L I E (or_introl NZ)) as D.
 change (instruction s k old i=GprOriginMatch.insn (GprOrigin.source s k i)) in D.
 destruct (lifetime _ _ _ _ n P J NZ) as (t&m&A&Run).
 pose proof (GprLastOp.allocated _ _ _ _ n t m P J A NZ) as Alloc.
 change (GprOrigin.source s k i=WbRobOrdinary.packet s t m) in Alloc.
 rewrite Alloc in D. rewrite D in Zero.
 pose proof (O _ _ A h V) as G.
 set (j:=CsrNormalSlotHistory.last_load s h).
 assert (JJ:(j<=k)%nat).
 { assert (Q:forall u, (CsrNormalSlotHistory.last_load s u<=u)%nat).
   { induction u as [|u IH];[reflexivity|]. cbn [CsrNormalSlotHistory.last_load].
     destruct (CsrNormalSlotMux.load _);lia. }
   exact (Nat.le_trans _ _ _ (Q h) (Nat.lt_le_incl _ _ (proj1 (proj1 V)))). }
 pose proof (prefix _ _ _ _ j P JJ) as T.
 pose proof (GprIqGrant.select _ _ _ _ _ _ _ T G) as R.
 assert (S0:(S t<=j)%nat) by (destruct R as (u&p&l&[U _]&_);fold j in U;lia).
 pose proof (proj1 (proj1 (proj2 A))) as M.
 pose proof (CsrPathIqZeroIssue.issued _ _ _ t m j 16304 T M (fun q B=>Run q ltac:(lia)) G Zero) as Y.
 change (CsrPathPrf.tag (CsrPathLink.src s h)=0) in Y.
 unfold CsrPathPrf.skip. rewrite Y. apply orb_true_r.
Qed.
Theorem coherent start env s k i :
 DutTrace.legal start env s (S k) -> let old:=fst (s k) in let x:=instruction s k old i in
 Priority.event (env k) (env (S k)) old i ->
 RobFlags.kind old i=7 -> CsrPathAllocation.origin s k old i ->
 CsrNormalBuffer.valid old=true -> bitSlice x 15 20=0 ->
 CsrPathSource.coherent s (CsrNormalSlotHistory.cycle s k) (CsrPathRs1.version old k i x).
Proof.
 intros L old x E K O V Zero.
 assert (N:k<>0%nat).
 { destruct k;[|lia]. destruct E as [_ [Reset _]]. destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Y & _).
   discriminate (Retire.unique _ _ _ _ _ Reset Y). }
 destruct (CsrPathWindow.latest _ _ _ _ (DutEdge.previous _ _ _ _ L) N V) as [W I].
 pose proof (blank _ _ _ _ _ _ L E K (conj W (or_introl (conj eq_refl I))) O Zero) as Q.
 change (CsrPathPrf.skip (fst(s (CsrNormalSlotHistory.cycle s k)))=true) in Q.
 unfold CsrPathSource.coherent,CsrPathRs1.version. rewrite Q,Zero. reflexivity.
Qed.
End CsrPathIqZeroRetire.
