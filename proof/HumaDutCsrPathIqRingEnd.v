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
Module CsrPathIqRingEnd.
Import CsrPathIqOrdered CsrPathIqVersionWriter StqFastTypeQBOrder CsrPathIqRingSlot
 CsrPathIqRingAcross CsrPathIqOnceRank WbRobRetained.
Lemma no_flush init env s u h p l:
 DutTrace.legal init env s u -> RobHistory.redirects env s u -> retired s u h ->
 writer env s u h p l -> forall q,(p<=q<u)%nat -> flag (fst(s q)) 89879=false.
Proof.
 intros L D E M q Q. destruct (CsrPathIqRingRoll.survives _ _ _ _ _ _ _ (Nat.pred p) L D E M
   ltac:(destruct M as (t&d&Y&[Z _]);lia) ltac:(intros x X;lia)) as (v&V&C&[[T [F _]] _]).
 destruct (Nat.lt_ge_cases q v).
 - exact (proj1 (proj2 (C q ltac:(destruct M as (t&d&Y&[Z _]);lia)))).
 - exact (proj1 (proj2 (F q ltac:(lia)))).
Qed.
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
Lemma past t j i m :
 (j<=k)%nat -> retired s j i -> writer env s j i t m -> younger u h j i ->
 (p<t)%nat -> stays env s a p t -> hidden (fst(s t)) a.
Proof.
 revert j i m. induction t as [t IH] using lt_wf_ind. intros j i m J B W O T S0.
 pose proof (prefix _ _ _ _ j L J) as L0.
 assert (N0:StqFastTypeQPlain.no_atomic s j) by (intros x b Y;apply N;lia).
 assert (P0:StqFastTypeQBUnited.pending env s j) by (intros x Y;apply P;lia).
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L0 N0 P0)) as D.
 assert (U:(u<=j)%nat) by (unfold younger in O;lia).
 pose proof (prefix _ _ _ _ u L0 U) as Lu.
 pose proof (proj1 (CsrPathIqSampled.active _ _ _ _ _ _ _ L0 D B W)) as Time.
 destruct (CsrPathIqRingFire.consumed _ _ _ _ _ _ _ _ Lu A M) as (Pos&z&Z&Addr&H&Cnt).
 assert (V:0<=a<128) by (rewrite <- Addr;apply Z.mod_pos_bound;lia).
 assert (G:forall v,(p<v<=t)%nat -> StqFastTypeQBNoKill.safe env s v t -> hidden (fst(s v)) a).
 { induction v as [|q G];intros Y C;[lia|].
   destruct (S0 q ltac:(lia)) as [R K].
   pose proof (prefix _ _ _ _ (S q) L0 ltac:(lia)) as Lq.
   destruct (flag (fst(s q)) 89879) eqn:X.
   - assert (u<=q)%nat.
     { destruct (Nat.le_gt_cases u q);[assumption|].
       rewrite (no_flush _ _ _ _ _ _ _ Lu ltac:(intros x Y0;apply D;lia) E M q ltac:(lia)) in X;discriminate. }
     exact (F q ltac:(lia) ltac:(intros x Y0;apply S0;lia) X).
   - destruct (flag (fst(s q)) 236994) eqn:Repair.
     + destruct (CsrPathIqRingRoll.previous init env s j i t m u h p l q L0 D N0 P0 B W O E M
         ltac:(lia) C R X Repair) as (v&r&y&b&V0&Ret&Wr&Ord&Y0&Edge&Bound&Save).
       refine (CsrPathIqRingAcross.saved _ _ _ y q b a Lq ltac:(lia) V
         ltac:(intros x A0;apply S0;lia) X Repair Bound Save _).
       destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ y Lq ltac:(lia))) as [d Obs].
       destruct (Nat.eq_dec p y) as [->|Diff].
       * pose proof (CsrPathIqRingSlot.ordered _ _ _ Addr
           (Z.lt_le_trans _ _ _ H (CsrPathFreeFire.bounded _ _ Obs))) as Rk.
         pose proof (covers (fst(s y)) b l ltac:(lia)). lia.
       * assert (Earlier:younger u h v r).
         { destruct Ord as [Y1|[-> ->]];[exact Y1|].
           destruct (CsrPathIqRollGap.unique _ _ _ _ _ _ _ _ _ Lu M Wr);congruence. }
         pose proof (IH y ltac:(lia) v r b ltac:(lia) Ret Wr Earlier ltac:(lia)
           ltac:(intros x A0;apply S0;lia)) as H0. unfold hidden in H0.
         pose proof (amount _ _ b Obs). lia.
     + destruct (Nat.eq_dec p q) as [<-|Diff].
       * exact (CsrPathIqRingSlot.consumed _ _ _ _ Lq R a V K z (conj X Repair) Addr H).
       * apply (preserved _ _ _ _ Lq R a V K (conj X Repair)). apply G;[lia|].
         intros x Y0. destruct (Nat.eq_dec x q) as [->|Z0];[exact (conj R (conj X Repair))|apply C;lia]. }
 exact (G t ltac:(lia) ltac:(intros x Y;lia)).
Qed.
End Run.
End CsrPathIqRingEnd.
