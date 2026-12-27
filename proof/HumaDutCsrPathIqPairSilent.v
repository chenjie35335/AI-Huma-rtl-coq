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

From Huma Require Import HumaDutWbRobRetained HumaDutStateNextPoolHistory HumaDutStateNextWindow
 HumaDutCsrPathIqOnceGate HumaDutCsrPathIqOnceBirth HumaDutCsrPathIqMoveOnly
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutStateNextArray HumaDutCsrPathIqOncePool
 HumaDutCsrPathIqPtrFinish HumaDutCsrPathRefGap HumaDutExDivTrace HumaDutBus.
Import Bus.
From Huma Require Import HumaDutCsrPathIqPairSource HumaDutCsrPathIqLiveOrder HumaDutCsrPathIqLiveHidden
 HumaDutCsrPathIqRingSlot HumaDutCsrPathIqRingFinish HumaDutCsrPathIqFillClosure HumaDutCsrPathIqOnceRank
 HumaDutNpcDeepTagUnited HumaDutStateNextExclusive HumaDutStqFastTypeQBPaidResident.
Module CsrPathIqPairSilent.
Import WbRobRetained StateNextPoolHistory StateNextWindow CsrPathIqOnceGate CsrPathIqOnceBirth
 CsrPathIqOnceRank CsrPathIqPairSource.
Lemma unspent_at init env s j n y b r v q:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 hand env s j n y b r v -> let a:=address (fst(s y)) r in last env s a v y q -> unspent env s j O a q.
Proof.
 intros L N P [(t&d0&T&Sel&Br&Sa) G] a Y.
 intros u h U H Before Ru E (p&D&Last).
 assert (O:(u<j)%nat) by (unfold CsrPathIqOnceGate.before in Before;lia).
 pose proof (prefix _ _ _ _ u L ltac:(lia)) as Lu.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N P)) as Dr.
 assert (C:claim env s u h p a) by (eexists;exact D).
 destruct (granted _ _ _ _ _ _ _ Lu U H E C) as (A&B&l&z&M&K&W&Q&F).
 destruct G as (R&V&Pick&_).
 pose proof (proj1 (proj1 T)) as Z. pose proof (proj1 Sel) as Pos.
 destruct (CsrPathIqLiveOrder.prior _ _ _ _ _ _ _ _ _ _ _ _ _ L Dr A W O Br Sa)
   as [Time|[Time Slot]].
 - assert (Flush:CsrPathIqRingFinish.flushed env s j).
   { apply (CsrPathIqFillClosure.flushed_at _ _ _ _ L N P). intros k i x c I J R0 E0 C0 w X S0 F0.
     exact (CsrPathIqPtrFinish.align _ _ _ _ L N P k i x c I J R0 E0 C0). }
   pose proof (CsrPathIqLiveHidden.all init env s j L N P u h p l a A W C
     (Flush u h p a ltac:(lia) H Ru E C) ltac:(lia) y ltac:(lia)
     ltac:(intros x X;apply (proj2 (proj2 Y));pose proof (proj1 Last);lia)) as Hidden.
   exact (CsrPathIqRingSlot.visible _ a r eq_refl (proj1 V) Hidden).
 - subst p. destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ y L ltac:(lia))) as [d Obs].
   assert (z=r).
   { unfold a,address in F.
     pose proof (Z.div_mod (head (fst(s y))+Z.of_nat z) 128 ltac:(lia)).
     pose proof (Z.div_mod (head (fst(s y))+Z.of_nat r) 128 ltac:(lia)). lia. }
   subst z. apply andb_prop in Q as [Q _].
   pose proof (StateNextExclusive.same_rank _ _ Obs _ _ _ K M (proj1 (proj1 (proj2 T))) Q Pick). lia.
Qed.
Lemma protected init env s k j n p m h v q:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 (0<j<k)%nat -> ExDivTrace.rst env j=true -> hand env s j n p m h v -> recorded_tag (fst(s j)) n=v ->
 v<>0 -> let a:=address (fst(s p)) h in last env s a v p q ->
 CsrPathIqOnceBirth.active env q j /\ 0<v<128 /\ CsrPathRefGap.guarded env s q j O v a.
Proof.
 intros L N P J R Hand Tag NZ a W.
 pose proof Hand as [(t&d0&D&S0&Br&Sa) G].
 pose proof (CsrPathIqOncePool.separated _ _ _ _ L N P (CsrPathIqPtrFinish.once _ _ _ _ L N P)) as Sep.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as U.
 pose proof (CsrPathIqMoveOnly.prior _ _ _ _ L N P j ltac:(lia) ltac:(intros x B;apply Sep;lia)) as F.
 pose proof (proj1 (proj1 D)) as T. pose proof (proj1 S0) as PS.
 assert (B:0<=a<128) by (apply Z.mod_pos_bound;lia).
 assert (X:v=StateNextArray.data (fst(s p)) a) by exact (proj2 (proj2 (proj2 (proj2 G)))).
 pose proof (prefix _ _ _ _ p U ltac:(lia)) as Lp.
 assert (V:0<v<128).
 { destruct (Frame.at_edge _ _ _ _ Lp) as [d H].
   assert (L0:0<=v<128) by (rewrite X;exact (proj1 (good_tap _ _ H 7 _ ltac:(lia) (proj2 (StateNextArray.fields _ B))))).
   change (v<>0) in NZ. lia. }
 assert (Prev:proved env s j O).
 { intros u l Pos M C R2 E0. unfold before in C. exact (Sep u ltac:(lia) R2 l M E0). }
 pose proof (proj1 W) as Q.
 destruct (start _ _ _ _ _ _ _ (prefix _ _ _ _ q U ltac:(lia)) B W) as [z K].
 pose proof (CsrPathIqMoveOnly.interval _ _ _ _ _ _ _ _ _ _ _ U R (proj1 (StqFastTypeQBPaidResident.current _ _ _ _ _ _ Br)) ltac:(rewrite Tag;exact NZ) D (proj2 PS) (proj1 (proj2 S0))
    ltac:(intros x M;exact (proj1 (proj2 (proj2 (proj2 (proj2 S0))) _ M))) W) as A.
 split;[exact A|]. split;[exact V|].
 exact (intact init env s k j L N P (proj2 J) F O q z a v ltac:(lia) ltac:(lia) V B K A Prev
    (unspent_at _ _ _ _ _ _ _ _ _ _ U ltac:(intros x i X0;apply N;lia) ltac:(intros x X0;apply P;lia) Hand W)).
Qed.
End CsrPathIqPairSilent.
