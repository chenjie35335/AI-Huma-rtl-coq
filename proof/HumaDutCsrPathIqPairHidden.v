From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutNpcDeepTagUnited.

From Huma Require Import HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutCsrPathIqRingSlot HumaDutCsrPathIqRingAcross.

From Huma Require Import HumaDutCsrPathIqCheckpoint HumaDutStateNextRetiredTag HumaDutEdge.
From Huma Require Import HumaDutCsrPathIqPairAge HumaDutCsrPathIqPairRank HumaDutCsrPathIqPairSource HumaDutStateNextWindow.
Module CsrPathIqPairHidden.
Import WbRobRetained CsrPathIqRingSlot CsrPathIqRingAcross CsrPathIqPairSource StateNextWindow.
Lemma all init env s k n p l z tag a t:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 hand env s k n p l z tag -> address (fst(s p)) z=a ->
 (p<t<=k)%nat -> stays env s a p t -> hidden (fst(s t)) a.
Proof.
 intros L N P M Addr.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N P)) as D.
 destruct (CsrPathIqPairRank.consumed _ _ _ _ _ _ _ _ _ L M) as [H Cnt].
 pose proof M as [(u&r&A&Sel&X&Sa0) _]. pose proof (proj1 Sa0) as Pos.
 clear A Sel X Sa0.
 assert (V:0<=a<128) by (rewrite <- Addr;apply Z.mod_pos_bound;lia).
 induction t as [t IH] using lt_wf_ind. intros Y S0. destruct t as [|q];[lia|].
   destruct (S0 q ltac:(lia)) as [R K].
   pose proof (prefix _ _ _ _ (S q) L ltac:(lia)) as Lq.
   pose proof (CsrPathIqPairAge.running _ _ _ _ _ _ _ _ _ L M q ltac:(lia)) as X.
   - destruct (flag (fst(s q)) 236994) eqn:Repair.
     + pose proof (StateNextRetiredTag.run _ _ _ _ (DutEdge.previous _ _ _ _ Lq) R) as Pow.
       destruct (CsrPathIqCheckpoint.saved _ _ _ _ Lq ltac:(intros x c A0;apply N;lia)
         ltac:(intros x A0;apply P;lia) ltac:(lia) Pow Repair) as (v&b&d&y&Br&Sa&Save).
       pose proof (proj1 (proj1 (proj2 Br))) as Bound. pose proof (proj1 Save) as Y0.
       assert (Ord:(p<y \/ (p=y /\ l<=b))%nat).
       { exact (CsrPathIqPairAge.preceding init env s k n p l z tag q v b d y L D M ltac:(lia) Repair Br Sa). }
       refine (CsrPathIqRingAcross.saved _ _ _ y q b a Lq ltac:(lia) V
         ltac:(intros x A0;apply S0;lia) X Repair Bound Save _).
       destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ y Lq ltac:(lia))) as [w Obs].
       destruct (Nat.eq_dec p y) as [->|Diff].
       * pose proof (CsrPathIqRingSlot.ordered _ _ _ Addr
           (Z.lt_le_trans _ _ _ H (CsrPathFreeFire.bounded _ _ Obs))) as Rk.
         pose proof (covers (fst(s y)) b l ltac:(lia)). lia.
       * pose proof (IH y ltac:(lia) ltac:(lia)
           ltac:(intros x A0;apply S0;lia)) as H0. unfold hidden in H0.
         pose proof (amount _ _ b Obs). lia.
     + destruct (Nat.eq_dec p q) as [<-|Diff].
       * exact (CsrPathIqRingSlot.consumed _ _ _ _ Lq R a V K z (conj X Repair) Addr H).
       * apply (preserved _ _ _ _ Lq R a V K (conj X Repair)). apply IH;[lia|lia|intros x B;apply S0;lia].
Qed.
End CsrPathIqPairHidden.
