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
From Huma Require Import HumaDutCacheLatch HumaDutCacheReply.
Module CacheCount.
Import MatchDecodeBus.
Definition pending st:=flag st 261672.
Lemma retained init env s j : DutTrace.legal init env s (S j) ->
 pending (fst (s (S j)))=true ->
 let st:=fst(s j) in powered (env j)=true /\ PtabCount.clear st=false /\
 flag st 158922=false /\ (FaCount.take st=true \/ (flag st 158921=false /\ pending st=true)).
Proof.
 intros L. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (reset _ _ _ _ P) as [d [H Z0]]. destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 destruct (Stq.on_trace _ _ _ _ P) as [a [T R]].
 pose proof (proj2 (WalkLive.load _ _ _ _ _ H Z0 J U)) as Q.
 rewrite (CacheLatch.update _ _ H) in Q.
 unfold pending,flag at 1. rewrite Q. destruct (powered _);[|discriminate].
 destruct (flag _ 158767);[discriminate|]. destruct (flag _ 158782) eqn:E;[discriminate|].
 intro X. split;[reflexivity|]. split;[|exact (CacheLatch.slot _ _ T R X)].
 pose proof (CsrIrq.lor _ _ H 158782 57 319 158743 260320 _ _ ltac:(vm_compute;reflexivity)
   (PtabCount.clearing _ _ H) (tap_bit _ _ H 260320 865 1261 ltac:(vm_compute;auto))) as C.
 rewrite (ReadRoute.bit_value _ _ _ _ C),orb_false_iff in E. exact (proj1 E).
Qed.
Theorem flow init env s j :
 DutTrace.legal init env s (S j) -> (0<j)%nat ->
 let st:=fst(s j) in let nxt:=fst(s(S j)) in
 Z.b2z (IqCount.push st)+Z.b2z (pending nxt) <=
 (if PtabCount.clear st then 0 else Z.b2z (FaCount.take st)+Z.b2z (pending st)).
Proof.
 intros L N st nxt. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (retained _ _ _ _ L) as A. cbv zeta in A. fold st nxt in A. fold st in H.
 destruct (IqCount.push st) eqn:T.
 - destruct (CacheReply.response d st H T) as [Y C]. rewrite C.
   destruct (flag st 158920) eqn:I.
   + destruct (CacheReply.idle _ _ H Y I) as [V R]. fold pending in *.
     destruct (pending st) eqn:B.
     * assert (F:FaCount.take st=false).
       { destruct (FaCount.take st) eqn:Q;[|reflexivity].
         pose proof (proj1 (proj2 (FaFlow.pop _ _ H Q))) as Z. change (pending st=false) in Z. congruence. }
       rewrite F. destruct (pending nxt);[destruct (A eq_refl) as (_&_&_&[D|[D _]]);congruence|cbn;lia].
     * destruct (R B) as [Q D]. rewrite Q.
       destruct (pending nxt);[destruct (A eq_refl) as (_&_&G&_);congruence|cbn;lia].
   + pose proof (CacheReply.busy _ _ H Y I) as V.
     pose proof (proj1 (WalkLive.occupied _ _ _ _ P N (WalkActive.reply _ _ H Y I))) as B.
     change (pending st=true) in B. rewrite B. destruct (FaCount.take st) eqn:F.
     * destruct (pending nxt);cbn;lia.
     * destruct (pending nxt);[destruct (A eq_refl) as (_&_&_&[D|[D _]]);congruence|cbn;lia].
 - destruct (pending nxt).
   + destruct (A eq_refl) as (_&C&_&[D|[_ D]]);rewrite C,D;destruct (FaCount.take st),(pending st);cbn;lia.
   + destruct (PtabCount.clear st),(FaCount.take st),(pending st);cbn;lia.
Qed.
End CacheCount.
