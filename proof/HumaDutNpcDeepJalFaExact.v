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
From Huma Require Import HumaDutRobDoneGrant HumaDutStq HumaDutWalkNextBareLive HumaDutFaCount HumaDutFaFlow HumaDutIqCount HumaDutPtabCount HumaDutMatchDecodeBus.
From Huma Require Import HumaDutCacheLatch HumaDutCacheReply HumaDutCacheCount.
Import MatchDecodeBus.
From Huma Require Import HumaDutNpcDeepJalFaCancel HumaDutNpcDeepJalFaRespond HumaDutNpcDeepJalFaAccept.
Module NpcDeepJalFaExact.
Theorem flow init env s j : DutTrace.legal init env s (S j) -> (0<j)%nat ->
 powered (env j)=true -> flag (fst(s j)) 158767=false -> flag (fst(s j)) 158782=false ->
 Z.b2z (IqCount.push (fst(s j))) + Z.b2z (CacheCount.pending (fst(s(S j)))) =
 Z.b2z (FaCount.take (fst(s j))) + Z.b2z (CacheCount.pending (fst(s j))).
Proof.
 intros L N G U K. set (st:=fst(s j)) in *. set (nxt:=fst(s(S j))).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Stq.on_trace _ _ _ _ P) as [a [T R]]. fold st in T,R.
 assert (F:FaCount.take st=true -> CacheCount.pending st=false /\ flag st 158920=true)
   by (intro V; exact (proj2 (FaFlow.pop _ _ T V))).
 apply Z.le_antisymm.
 - pose proof (CsrIrq.lor _ _ T 158782 57 319 158743 260320 _ _ ltac:(vm_compute;reflexivity)
     (PtabCount.clearing _ _ T) (tap_bit _ _ T 260320 865 1261 ltac:(vm_compute;auto))) as C.
   rewrite (ReadRoute.bit_value _ _ _ _ C),orb_false_iff in K.
   pose proof (CacheCount.flow _ _ _ _ L N) as A. cbv zeta in A. fold st nxt in A.
   now rewrite (proj1 K) in A.
 - destruct (IqCount.push st) eqn:I.
   + destruct (FaCount.take st);[rewrite (proj1 (F eq_refl))|];destruct (CacheCount.pending st),(CacheCount.pending nxt);cbn;lia.
   + assert (D:flag st 330792=true -> CacheCount.pending nxt=true).
     { destruct (reset _ _ _ _ P) as [d [H Z0]]. destruct (DutEdge.at_edge _ _ _ _ L) as [e [J A]].
       pose proof (proj2 (WalkLive.load _ _ _ _ _ H Z0 J A)) as Q.
       rewrite (CacheLatch.update _ _ H) in Q. fold st nxt in Q. rewrite G,U,K in Q.
       unfold CacheCount.pending,flag. now rewrite Q. }
     destruct (FaCount.take st) eqn:Y.
     * destruct (F eq_refl) as [B E]. rewrite B.
       destruct (proj2 (NpcDeepJalFaRespond.idle _ _ T K E I) B) as [V X].
       rewrite (D (NpcDeepJalFaAccept.accept _ _ T R Y V X)). cbn;lia.
     * destruct (CacheCount.pending st) eqn:B;[|destruct (CacheCount.pending nxt);cbn;lia].
       assert (W:flag st 158921=false).
       { destruct (flag st 158920) eqn:E.
         - exact (proj1 (NpcDeepJalFaRespond.idle _ _ T K E I) B).
         - exact (NpcDeepJalFaRespond.busy _ _ T K E (NpcDeepJalFaCancel.phase_live _ _ _ _ P N B) I). }
       rewrite (D (WalkActive.keep _ _ T R B W)). cbn;lia.
Qed.
End NpcDeepJalFaExact.
