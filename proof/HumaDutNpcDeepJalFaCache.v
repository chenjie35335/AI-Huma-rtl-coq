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
From Huma Require Import HumaDutCacheLatch HumaDutCacheReply HumaDutCacheCount HumaDutMatchFront HumaDutMatchPipeEdge.
Import MatchFront.
From Huma Require Import HumaDutNpcDeepJalFaSlot HumaDutWalkNextIqOrigin HumaDutWalkNextIqLookup HumaDutWbRobRetained.
Import CacheCount.
Module NpcDeepJalFaCache.
Fixpoint last (s:nat->IFF) j:=
 match j with
 | O=>None
 | S m=>if FaCount.take (cycle s m) then Some m else last s m
 end.
Definition request s j:=if pending (cycle s j) then last s j else Some j.
Lemma step init env s j : DutTrace.legal init env s (S j) -> pending (cycle s (S j))=true ->
 word (cycle s (S j)) 261671=if FaCount.take (cycle s j) then word (cycle s j) 160228 else word (cycle s j) 261671.
Proof.
 intros L V. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (MatchDecodeBus.reset _ _ _ _ P) as [d [H Z0]]. destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 destruct (Stq.on_trace _ _ _ _ P) as [a [T R]].
 pose proof (proj2 (WalkLive.load _ _ _ _ _ H Z0 J U)) as Q.
 rewrite (CacheLatch.update _ _ H) in Q.
 unfold pending,flag,cycle in V. rewrite Q in V. destruct (MatchDecodeBus.powered _) eqn:X;[|discriminate].
 destruct (flag _ 158767) eqn:B;[discriminate|]. destruct (flag _ 158782) eqn:E;[discriminate|].
 pose proof (ArbBus.driven d (fst(s j)) (ArbBus.Wire 105 (Tap 159068 105 None 543 771))
    330606 564 682 true H Z0 ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity)) as A.
 change (word (fst(s j)) 330606 = word (fst(s j)) 159068) in A.
 pose proof (Capture.capture _ _ _ J U 32 (Tap 261671 32 None 866 1108)
    (Tap 330606 105 (Some 72) 564 682) ltac:(vm_compute;repeat constructor;discriminate)) as G.
 change (word (cycle s (S j)) 261671=cut (word (fst(s j)) 330606) 72 32) in G.
 rewrite G,A,(proj1 (WalkMissMux.run _ _ H E B)). exact (NpcDeepJalFaSlot.pick _ _ T R V).
Qed.
Lemma held init env s j: DutTrace.legal init env s j -> (0<j)%nat -> pending (cycle s j)=true ->
 exists f, (0<f<j)%nat /\ last s j=Some f /\ FaCount.take (cycle s f)=true /\
 word (cycle s j) 261671=word (cycle s f) 160228.
Proof.
 induction j as [|j IH];intros L N V;[lia|].
 destruct (CacheCount.retained _ _ _ _ L V) as (X&_&_&Y).
 assert (B:(0<j)%nat).
 { destruct j;[rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in X;discriminate|lia]. }
 rewrite (step _ _ _ _ L V). cbn [last]. destruct (FaCount.take (cycle s j)) eqn:F.
 - exists j. split;[lia|auto].
 - destruct Y as [Y|[_ Y]];[change (FaCount.take (cycle s j)=true) in Y;congruence|].
   destruct (IH (DutEdge.previous _ _ _ _ L) B Y) as (u&A&C&D&E).
   exists u. split;[lia|auto].
Qed.
Theorem delivered init env s j: DutTrace.legal init env s j -> (0<j)%nat -> flag (cycle s j) 159120=true ->
 exists f, (0<f<=j)%nat /\ request s j=Some f /\ FaCount.take (cycle s f)=true /\
 word (cycle s j) 160128=word (cycle s f) 160228.
Proof.
 intros L N V. destruct (Frame.at_edge _ _ _ _ L) as [d H]. unfold request.
 assert (C:word (cycle s j) 160128=if pending (cycle s j) then word (cycle s j) 261671 else word (cycle s j) 160228).
 { destruct (flag (cycle s j) 158920) eqn:I.
   - exact (WalkIdle.pc d (cycle s j) H (conj V I)).
   - pose proof (proj1 (WalkLive.occupied _ _ _ _ L N (WalkActive.reply _ _ H V I))) as P.
     change (pending (cycle s j)=true) in P. rewrite P. exact (proj1 (WalkMissStep.swap d _ H V I)). }
 destruct (pending (cycle s j)) eqn:B.
 - destruct (held _ _ _ _ L N B) as (u&A&F&T&E). exists u. split;[lia|]. exact (conj F (conj T (eq_trans C E))).
 - exists j. split;[lia|]. split;[reflexivity|]. split;[|exact C].
   destruct (flag (cycle s j) 158920) eqn:I.
   + exact (proj1 (proj2 (CacheReply.idle d (cycle s j) H V I) B)).
   + pose proof (proj1 (WalkLive.occupied _ _ _ _ L N (WalkActive.reply _ _ H V I))) as P.
     change (pending (cycle s j)=true) in P. congruence.
Qed.
End NpcDeepJalFaCache.
