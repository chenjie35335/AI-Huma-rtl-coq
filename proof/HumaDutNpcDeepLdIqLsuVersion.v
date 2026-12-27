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

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical.

From Huma Require Import HumaDutRobDoneHistory.

From Huma Require Import HumaDutRobDoneSpan.

From Huma Require Import HumaDutStqFastTypeQBOrder.

From Huma Require Import HumaDutCsrPathIqOrdered.
From Huma Require Import HumaDutNpcDeepLdIqLsuConsistent HumaDutCsrPathIqLoadResult
 HumaDutStateNextProducer HumaDutStateNextLocal HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutEdge HumaDutPriority HumaDutRobDoneSpan HumaDutRobDonePhysical
 HumaDutNpcDeepLdIqLsuStable.
From Huma Require Import HumaDutNpcDeepLdIqLsuAge HumaDutStqFastTypeQBHeldQuietRat
 HumaDutStqFastTypeQBHeldQuiet HumaDutNpcDeepLdIqVersion HumaDutNpcDeepTagUnited HumaDutFrontRetired
 HumaDutCsrPathIqLoadMatch HumaDutCsrPathIqRatAlign HumaDutCsrPathCompletion HumaDutStqDataVersion
 HumaDutExDivTrace HumaDutRobDoneSurvivor HumaDutWbRobNonzero HumaDutWbRobGeneration
 HumaDutStateNextLocal.
Module NpcDeepLdIqLsuVersion.
Import WbRobRetained StqDataVersion NpcDeepLdIqLsuConsistent CsrPathIqOrdered StqFastTypeQBOrder.
Section Value.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j i t m p n:nat) (r z:Z).
Hypotheses (L:DutTrace.legal init env s (S j))
 (E:Priority.event (env j) (env(S j)) (fst(s j)) i)
 (I:(i<8)%nat) (N:StqFastTypeQPlain.no_atomic s (S j))
 (D:WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m)
 (R:0<r<32) (T:(S t<=p<j)%nat).
Let v:=version (fst(s j)) j i r.
Hypotheses (NZ:snd v<>0)
 (M:StateNextProducer.mem_result (fst(s p)) n (snd v) z).
Lemma earlier : exists a b, WbRobGeneration.origin env s p n a b /\ younger (S a) b (S t) m.
Proof.
 pose proof (NpcDeepLdIqVersion.generation _ _ _ _ _ _ _ L E I N D) as G.
 pose proof (FrontRetired.pending _ _ _ _ L N) as P.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N P)) as Rd.
 pose proof (CsrPathIqLoadResult.active _ _ _ _ p _ _ _ L N ltac:(lia) M) as A.
 pose proof (CsrPathIqLoadMatch.tag _ _ _ _ p _ _ _ L N ltac:(lia) M) as Tag.
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as K.
 destruct (WbRobGeneration.source _ _ _ _ _ K
   (RobHistory.resident_source _ _ _ _ n K ltac:(lia) ltac:(intros u U;apply Rd;lia)
    (conj (proj1 A) (proj1 (RobSurvivor.member _ _ (proj1 A)) (proj1 (proj2 A)))))) as (a&b&X).
 exists a,b. split;[exact X|].
 assert (Order: younger (S a) b (S t) m \/ (t<a \/ t=a /\ m<=b)%nat) by (unfold younger;lia).
 destruct Order as [O|O];[exact O|exfalso].
 assert (Late:forall d l,WbRobNonzero.allocated_lane s p n d l -> (t<d \/ t=d /\ m<=l)%nat)
   by (intros d l Q;destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ K Q (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ K X))) as [-> ->];lia).

 assert (Interval:forall u,(p<=u<=j)%nat -> ExDivTrace.rst env u=true)
   by (intros u W;apply StqFastTypeQBHeldQuiet.rst;exact (NpcDeepLdIqVersion.power _ _ _ _ _ _ _ L E I N D u ltac:(lia))).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [e F].
 assert (Ret:retired s j i) by (split;[lia|exact (proj1 (proj2 (RobSpan.spec _ _ F) i) (proj2 (proj2 E)))]).
 assert (Res:StateNextLocal.reserved (fst(s p)) n) by (split;[exact A|rewrite Tag;exact NZ]).
 refine (StqFastTypeQBHeldQuietRat.clean_lane init env s (S j) j i t m p n L N P
     ltac:(lia) Interval Ret G Res Late j ltac:(lia) i r ltac:(lia) ltac:(lia) R _).
 rewrite Tag; symmetry; destruct j;[lia|exact (CsrPathIqRatAlign.version _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I R)].
Qed.
Theorem stable k:
 (p<k)%nat -> permitted (fst(s p)) n ->
 NpcDeepLdIqLsuStable.stable s (S t) k (snd v) (fst v).
Proof.
 intros P U. destruct earlier as [a [b [X Y]]].
 pose proof (NpcDeepLdIqVersion.generation _ _ _ _ _ _ _ L E I N D) as G.
 destruct (NpcDeepLdIqLsuAge.retired_after _ _ _ _ _ _ _ _ _ _ _ _ _ L N E G Y T X M)
    as (h&l&Time&Ev&W&Idx&Live).
 pose proof (bounded (fst(s j)) j i r) as B. fold v in B.
 pose proof (proj1 (proj1 X)) as A.
 exact (NpcDeepLdIqLsuConsistent.stable init env s (S j) h l n (S a) p (snd v) z (S t) k (fst v)
     L N ltac:(lia) Ev W Idx Live ltac:(lia) M U ltac:(lia)).
Qed.
End Value.
End NpcDeepLdIqLsuVersion.
