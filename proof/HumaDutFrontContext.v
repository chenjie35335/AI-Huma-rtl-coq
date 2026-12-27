From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutIqCount HumaDutIqCountEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutFifoHistory HumaDutWalkNextIqStep HumaDutWalkNextIqOrigin HumaDutWalkNextIqRead.
From Huma Require Import HumaDutSlots HumaDutWalkNextBareLive HumaDutReadRoute  HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutWalkNextBareTrace HumaDutWalkNextIqRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.
From Huma Require Import HumaDutPtabCount HumaDutPtabCountEdge HumaDutFrontFlow.
From Huma Require Import HumaDutFifoOrder HumaDutFrontBalance HumaDutPtabBound
 HumaDutPtabFlow HumaDutIqOccupied HumaDutFrontIq HumaDutFrontPacket.
From Huma Require Import HumaDutReadTree HumaDutTrapPriority HumaDutResult HumaDutRobFlags.
From Huma Require Import HumaDutCacheFlush HumaDutCsrPathHeld HumaDutCsrPathTrapHeld HumaDutModeDut
 HumaDutTrapNext HumaDutTrapLogic HumaDutCsrNormalDut HumaDutCsrPathProgress HumaDutPipeline HumaDutPtwNextRetire HumaDutCacheOrder HumaDutCacheCount HumaDutNpcDeepJalFaCache HumaDutFaFlow HumaDutNpcDeepJalFaCacheLive HumaDutFaCount.
Module FrontContext.
Import MatchDecodeBus MatchFront.
Definition context st := (word st 235481,word st 235493).
Lemma quiet d st : observed d st -> flag st 89879=false -> ModeDut.next_mode st=word st 235493.
Proof.
 intros H N. destruct (CsrNormalDut.controls _ _ H (CsrPathTrapHeld.quiet _ _ H N)) as [M S0].
 pose proof (ReadRoute.bit_value _ _ _ _ (proj1 (ModeDut.controls _ _ H))) as V.
 rewrite (ReadRoute.bit_value _ _ _ _ M),(ReadRoute.bit_value _ _ _ _ S0),andb_true_r in V.
 assert (Q:word st 89888=0).
 { rewrite (TrapPriority.encoded _ _ H),N. unfold TrapPriority.select.
   rewrite CsrPathProgress.masked_zero. reflexivity. }
 unfold ModeDut.next_mode. rewrite (ReadRoute.bit_value _ _ _ _ M),<-V.
 unfold TrapLogic.selected,TrapLogic.bit_set,TrapLogic.event. cbn [pick key offset].
 rewrite Q. reflexivity.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Lemma step j : DutTrace.legal init env s (S j) -> powered (env j)=true ->
 PtabCount.clear (cycle s (S j))=false -> context (cycle s (S j))=context (cycle s j).
Proof.
 intros L A B. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite (CacheFlush.clear d (cycle s (S j)) H),orb_false_iff in B.
 pose proof (CacheFlush.capture _ _ _ _ 260323 865 1264 331213 295 218 (node 158387) (fun st=>flag st 158387)
  L ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
  (fun d st G=>ReadTree.good_bit _ _ _ _ (tap_bit d st G 158387 288 204 ltac:(vm_compute;auto)))) as X.
 rewrite (proj1 B),A in X.
 destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [e [G Z0]].
 pose proof (RobFlags.either e (fst(s j)) G (Result.P 158387 288 204) (node 89879) (node 236994) _ _
   ltac:(vm_compute;reflexivity) (tap_bit _ _ G 89879 287 110 ltac:(vm_compute;auto))
     (tap_bit _ _ G 236994 849 1022 ltac:(vm_compute;auto))) as D.
 change (false=flag (fst(s j)) 158387) in X.
 pose proof (ReadRoute.bit_value _ _ _ _ D) as K. cbn [Result.id] in K. rewrite K in X.
 symmetry in X. apply orb_false_iff in X as [N _].
 unfold context,cycle. f_equal.
 - exact (CsrPathHeld.step _ _ _ _ CsrPathHeld.SATP L A N).
 - change (TrapLogic.mode (fst(s(S j)))=word (fst(s j)) 235493).
   rewrite (TrapNext.privilege_step _ _ _ _ L),(ReadRoute.bit_value _ _ _ _ Z0),A.
   exact (quiet _ _ G N).
Qed.
Theorem stable b j : DutTrace.legal init env s j -> (b<=j)%nat ->
 (forall k,(b<=k<j)%nat -> powered (env k)=true /\ PtabCount.clear (cycle s (S k))=false) ->
 context (cycle s j)=context (cycle s b).
Proof.
 exact (Pipeline.stable eq (@eq_refl _) (@eq_trans _) (DutTrace.legal init env s)
  (fun k=>context (cycle s k)) _ (DutEdge.previous _ _ _)
  (fun k L X=>step k L (proj1 X) (proj2 X)) b j).
Qed.
Theorem lookup v q h k t p u : DutTrace.legal init env s v ->
 FrontPacket.path env s v q h k t p -> PtwRetire.latest s t u ->
 context (cycle s k)=context (cycle s u).
Proof.
 intros L P (B&I&Z).
 destruct (CacheOrder.issued _ _ _ _ _ _ _ _ _ L P) as (f&R&T&_&A&_).
 destruct (NpcDeepJalFaCacheLive.window _ _ _ _ _ _ L A) as (D&_&W&C).
 destruct A as (r&(_&a&_&_&O&_)&_).
 destruct P as (M&K&_&_&_&_&Y&_).
 assert (r=t) by congruence. subst r.
 destruct (Frame.at_edge _ _ _ _ (WalkOrigin.prefix _ _ _ _ f L ltac:(lia))) as [d H].
 pose proof (proj2 (proj2 (FaFlow.pop d (cycle s f) H T))) as E.
 assert (J:(f<=t)%nat).
 { unfold NpcDeepJalFaCache.request in R. destruct (CacheCount.pending _).
   - pose proof (CacheOrder.saved _ _ _ R). lia.
   - injection R as <-. lia. }
 assert (U:(f<=u)%nat).
 { destruct (Nat.lt_ge_cases u f);[|lia].
   change (flag (fst (s f)) 158920=true) in E. rewrite (Z f ltac:(lia)) in E. discriminate. }
 apply stable;[exact (WalkOrigin.prefix _ _ _ _ k L ltac:(lia))|lia|].
 intros m N. split;[exact (proj1 (W m ltac:(lia)))|].
 destruct (Nat.eq_dec (S m) k) as [->|N0];[exact C|exact (proj2 (W (S m) ltac:(lia)))].
Qed.
End Trace.
End FrontContext.
