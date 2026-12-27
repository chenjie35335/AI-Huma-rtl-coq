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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutNpcDeepLdIssue HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdSeed HumaDutNpcDeepLdIqMemory HumaDutWbRobEdge HumaDutLdOwnerRead
 HumaDutNpcDeepLdBrLive HumaDutNpcDeepTagUnited HumaDutFrontRetired HumaDutEdge HumaDutBus.
From Huma Require Import HumaDutCsrPathIqLoadPending HumaDutCsrPathIqLoadResult HumaDutStateNextProducer HumaDutRobDoneIndex HumaDutWbRobRetained.
Module StqFastTypeQBWakePending.
Import NpcDeepLdWindow.
Lemma pending init env s t q n:
 DutTrace.legal init env s (S t) -> StqFastTypeQPlain.no_atomic s t ->
 (0<t)%nat -> 0<=q<64 -> present s q t=true -> LdOwnerRead.index (fst(s t)) q=Z.of_nat n ->
 ~WbRobEdge.ready (fst(s t)) n.
Proof.
 intros L N T Q B R.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (CsrPathIqLoadPending.closes _ _ _ _ P N) as I.
 destruct (NpcDeepTagUnited.maintained _ _ _ _ P N (FrontRetired.pending _ _ _ _ P N)) as [Dr [_ G0]].
 pose proof (NpcDeepLdIssue.maintained _ _ _ _ _ P Q Dr G0 I) as O.
 destruct (NpcDeepLdBrLive.previous_generation _ _ _ _ q t n L ltac:(lia) Q O B R) as (k&W&V&U).
 assert (Nb:(n<128)%nat) by (unfold LdOwnerRead.index in R;pose proof (Z.mod_pos_bound (Bus.word (fst(s t)) (LdOwnerRead.ff q 14)) 128 ltac:(lia));lia).
 intro F.
 destruct (NpcDeepLdSeed.executed _ _ _ _ _ _ _ P Q W R ltac:(intros p M;apply U;lia) F)
   as (a&M&D&J&_).
 pose proof (f_equal (@fst Z Z) (older _ _ _ _ _ _ a P Q W ltac:(lia))) as G.
 change (LdOwnerRead.index (fst(s a)) q=LdOwnerRead.index (fst(s t)) q) in G.
 rewrite R in G.
 pose proof (proj2 (proj2 (proj2 W)) a M) as [Z0 Z1].
 assert (H:present s q a=true).
 { destruct a as [|a];[lia|]. destruct (Nat.eq_dec a k) as [->|E];[exact (proj1 (proj2 W))|].
   exact (proj1 (proj2 (proj2 (proj2 W)) a ltac:(lia))). }
 unfold run in Z0. rewrite (proj1 (I a ltac:(lia) q Q) n G H Z1 D J) in Z0. discriminate.
Qed.
Theorem memory init env s k j n a z :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (j<k)%nat ->
 StateNextProducer.mem_result (fst(s j)) n a z ->
 Z.testbit (RobIndex.phy_pending (fst(s j)) n) 0=true.
Proof.
 intros L N J M.
 destruct (CsrPathIqLoadResult.selected _ _ _ _ _ _ _ _ L N J M) as [T (r&q&I&X&G&Q&E)].
 pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [d H].
 apply not_false_iff_true. exact (pending _ _ _ _ _ _ P ltac:(intros u i B;apply N;lia) T Q
   (proj1 (andb_prop _ _ (NpcDeepLdIqMemory.sent _ _ _ _ H I X G))) E).
Qed.
End StqFastTypeQBWakePending.
