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

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter
 HumaDutCsrPathIqSampled HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQBUnited HumaDutNpcDeepTagUnited.

From Huma Require Import HumaDutCsrPathIqOnceRank HumaDutCsrPathFreeFire HumaDutRobDoneHistory.
From Huma Require Import HumaDutCsrPathIqRingFire.
From Huma Require Import HumaDutCsrPathIqRingSlot HumaDutCsrPathIqRingAcross
 HumaDutStqFastTypeQBNoKill HumaDutCsrPathIqRollGap.
From Huma Require Import HumaDutCsrPathIqRingRoll.
From Huma Require Import HumaDutCsrPathIqRingEnd HumaDutCsrPathIqLiveOrder HumaDutCsrPathIqCheckpoint
 HumaDutStateNextRetiredTag HumaDutExDivTrace HumaDutEdge.
Module CsrPathIqLiveHidden.
Import CsrPathIqOrdered CsrPathIqVersionWriter StqFastTypeQBOrder CsrPathIqRingSlot
 CsrPathIqRingAcross CsrPathIqOnceRank WbRobRetained.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis N:StqFastTypeQPlain.no_atomic s k.
Hypothesis P:StqFastTypeQBUnited.pending env s k.
Variables (u h p l:nat) (a:Z).
Hypothesis E:retired s u h.
Hypothesis M:writer env s u h p l.
Hypothesis A:claim env s u h p a.
Hypothesis F:forall q,(u<=q<k)%nat -> stays env s a p (S q) ->
 flag (fst(s q)) 89879=true -> hidden (fst(s(S q))) a.
Hypothesis U:(u<=k)%nat.
Lemma all t:(p<t<=k)%nat -> stays env s a p t -> hidden (fst(s t)) a.
Proof.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N P)) as D.
 pose proof (prefix _ _ _ _ u L U) as Lu.
 destruct (CsrPathIqRingFire.consumed _ _ _ _ _ _ _ _ Lu A M) as (Pos&z&Z&Addr&H&Cnt).
 assert (V:0<=a<128) by (rewrite <- Addr;apply Z.mod_pos_bound;lia).
 induction t as [t IH] using lt_wf_ind. intros Y S0. destruct t as [|q];[lia|].
   destruct (S0 q ltac:(lia)) as [R K].
   pose proof (prefix _ _ _ _ (S q) L ltac:(lia)) as Lq.
   destruct (flag (fst(s q)) 89879) eqn:X.
   - assert (u<=q)%nat.
     { destruct (Nat.le_gt_cases u q);[assumption|].
       rewrite (CsrPathIqRingEnd.no_flush _ _ _ _ _ _ _ Lu ltac:(intros x Y0;apply D;lia) E M q ltac:(lia)) in X;discriminate. }
     exact (F q ltac:(lia) ltac:(intros x Y0;apply S0;lia) X).
   - destruct (flag (fst(s q)) 236994) eqn:Repair.
     + pose proof (StateNextRetiredTag.run _ _ _ _ (DutEdge.previous _ _ _ _ Lq) R) as Pow.
       destruct (CsrPathIqCheckpoint.saved _ _ _ _ Lq ltac:(intros x c A0;apply N;lia)
         ltac:(intros x A0;apply P;lia) ltac:(lia) Pow Repair) as (v&b&d&y&Br&Sa&Save).
       pose proof (proj1 (proj1 (proj2 Br))) as Bound. pose proof (proj1 Save) as Y0.
       assert (Ord:(p<y \/ (p=y /\ l<=b))%nat).
       { destruct (Nat.lt_ge_cases u q).
         - pose proof (CsrPathIqLiveOrder.prior _ _ _ _ _ _ _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ Lq)
             ltac:(intros x A0;apply D;lia) E M ltac:(lia) Br Sa) as O. unfold younger in O;lia.
         - exact (CsrPathIqLiveOrder.preceding init env s u h p l q v b d y Lu ltac:(intros x A0;apply D;lia) E M
              ltac:(lia) Repair Br Sa). }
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
End Run.
End CsrPathIqLiveHidden.
