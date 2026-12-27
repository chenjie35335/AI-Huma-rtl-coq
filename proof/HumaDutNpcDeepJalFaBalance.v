From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
From Huma Require Import HumaDutWalkNextBare HumaDutWalkNextBareIdle HumaDutStqWrite
  HumaDutPrfEdge HumaDutWalkNextBareMissMux HumaDutWalkNextBareMissStep HumaDutWalkNextBareMissTrace.
Import ArbBus StqWrite WalkMissMux.
From Huma Require Import HumaDutWalkNextBarePhase HumaDutWalkNextBareStop HumaDutWalkNextBareActive.
Import WalkPhase.
From Huma Require Import HumaDutStq HumaDutWalkNextBareLive HumaDutFaCount HumaDutFaFlow HumaDutIqCount HumaDutPtabCount HumaDutMatchDecodeBus.
From Huma Require Import HumaDutCacheCount HumaDutFaSafe HumaDutIqCountEdge HumaDutPtabCountEdge
 HumaDutPtabCredit HumaDutPtabBound HumaDutPtabFlow HumaDutPtabPipeline HumaDutPtabIssue HumaDutMatchPipeEdge.
From Huma Require Import HumaDutCacheFlush HumaDutNpcDeepJalFaExact HumaDutFrontBalance.
Module NpcDeepJalFaBalance.
Import PtabCredit PtabBound MatchDecodeBus CacheCount FrontBalance.
Theorem equal init env s j : DutTrace.legal init env s (S j) ->
 PtabCount.clear (fst(s(S j)))=false ->
 FaCount.size (fst(s(S j))) + Z.b2z (pending (fst(s(S j)))) + IqCount.size (fst(s(S j))) =
 used (fst(s(S j))).
Proof.
 induction j as [|j IH];intros L N.
 - pose proof (MatchPipeEdge.begin_reset _ _ _ _ L) as B.
   assert (A:pending (fst(s 1%nat))=false).
   { destruct (pending _) eqn:F;[|reflexivity].
     pose proof (proj1 (retained _ _ _ _ L F)). congruence. }
   unfold used. destruct (PtabPipeline.capture _ _ _ _ L) as [C D].
   rewrite C,D,(FaCount.transition _ _ _ _ L),(proj1 (IqCountEdge.transition _ _ _ _ L)),
     (proj1 (PtabCountEdge.transition _ _ _ _ L)),B,A. reflexivity.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   pose proof (PtabBound.maintained _ _ _ _ P) as U. specialize (IH P). pose proof (FrontBalance.maintained _ _ _ _ P) as Prev.
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   pose proof (flow _ _ _ _ L ltac:(lia)) as V. cbv zeta in V.
   destruct (PtabPipeline.capture _ _ _ _ L) as [C D].
   unfold used. rewrite C,D,(FaCount.transition _ _ _ _ L),(proj1 (IqCountEdge.transition _ _ _ _ L)),
     (proj1 (PtabCountEdge.transition _ _ _ _ L)).
   set (st:=fst (s (S j))) in *.
   destruct (powered (env (S j))) eqn:Y.
   2: { assert (A:pending (fst(s (S(S j))))=false).
        { destruct (pending (fst(s (S(S j))))) eqn:F;[|reflexivity].
          pose proof (proj1 (retained _ _ _ _ L F)). congruence. }
        rewrite A. reflexivity. }
   cbn [andb].
   destruct (occupancy _ _ H Prev U) as [F I].
   pose proof (prediction d st H U (proj1 Prev)) as E.
   rewrite (FaSafe.update _ _ H F).
   destruct (sizes _ _ H) as (NF&NI&NP).
   pose proof (FaSafe.bound _ _ H) as K. destruct Prev as [Q R].
   pose proof (number (IqCount.push st)). pose proof (number (pending (fst(s (S(S j)))))).
   pose proof (number (IqCount.take st)).
   assert (T:IqCount.take st=true -> PtabCount.clear st=false /\ IqCount.size st<>0).
   { unfold IqCount.take. rewrite !andb_true_iff,!negb_true_iff,Z.eqb_neq. change (IqCount.clear st) with (PtabCount.clear st). tauto. }
   unfold IqCount.count. change (IqCount.clear st) with (PtabCount.clear st).
   destruct (PtabCount.clear st) eqn:B.
   + destruct (IqCount.take st);[destruct (T eq_refl);discriminate|]. cbn [Z.b2z].
     rewrite Z.mod_small;lia.
   + specialize (K eq_refl). specialize (IH eq_refl).
     assert (Z.b2z (IqCount.take st)<=IqCount.size st).
     { destruct (IqCount.take st);cbn [Z.b2z];[destruct (T eq_refl);lia|lia]. }
     assert (D0:flag st 158782=false).
     { pose proof (CsrIrq.lor _ _ H 158782 57 319 158743 260320 _ _ ltac:(vm_compute;reflexivity)
         (PtabCount.clearing _ _ H) (tap_bit _ _ H 260320 865 1261 ltac:(vm_compute;auto))) as W.
       rewrite (ReadRoute.bit_value _ _ _ _ W),B. exact (CacheFlush.fence _ _ _ _ P B). }
     pose proof (NpcDeepJalFaExact.flow _ _ _ _ L ltac:(lia) Y (CacheFlush.later _ _ _ _ L Y N) D0) as W.
     fold st in W. rewrite Z.mod_small;lia.
Qed.
End NpcDeepJalFaBalance.
