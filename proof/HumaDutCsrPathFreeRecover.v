From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutStateNextWindow HumaDutStateNextDepth.
From Huma Require Import HumaDutRobDoneTally.

From Huma Require Import HumaDutCsrPathFreeOrigin.
From Huma Require Import HumaDutCsrPathFreeTag.
From Huma Require Import HumaDutStateNextPushRank.
From Huma Require Import HumaDutExDivTrace HumaDutStateNextPushSpan HumaDutStateNextPushIndex
 HumaDutStateNextPoolHistory HumaDutCsrPathFreeZero.
From Huma Require Import HumaDutCsrPathFreeRetire HumaDutCsrPathFreeOrigin
 HumaDutStateNextRetiredTag.
From Huma Require Import HumaDutCsrPathFreeSnapshot HumaDutSpecClock HumaDutSpecCheckpoint
 HumaDutSpecRegister HumaDutCsrPathFreeHole HumaDutStateNextPushEvent HumaDutStateNextReusedTag
 HumaDutWbRobNonzero.
Module CsrPathFreeRecover.
Import CsrPathFreeSnapshot CsrPathFreeHole StateNextWindow StateNextDepth StateNextPushIndex StateNextPushSpan StateNextPoolHistory.
Definition overrun st :=
 let bound:=tailptr st+rank st 8 in
 head st<=tailptr st /\ 95<=tailptr st /\ bound<128 /\ flag st 89879=true /\ bound<word st 218442.
Lemma step init env s p a k :
 DutTrace.legal init env s p -> 95<=a<128 -> (k<p)%nat -> ExDivTrace.rst env k=false ->
 kept env s a k p ->
 (forall j,(k<j<p)%nat -> ~overrun (fst(s j))) ->
 (forall j,(k<j<p)%nat -> ~crossed (fst(s j))) /\ all_saved (fst(s p)).
Proof.
 induction p as [|p IH];intros L A K R W C;[lia|].
 destruct (Nat.eq_dec k p) as [->|N].
 { split;[intros;lia|]. intros q Q.
   rewrite (SpecClock.tick _ _ _ _ _ L Q (SpecCheckpoint.checked _ Q)).
   change (MatchDecodeBus.powered (env p)=false) in R. rewrite R.
   unfold tailptr. rewrite (tail _ _ _ _ L). change (ExDivTrace.rst env p=false) in R. rewrite R.
   change (0<=95). lia. }
 destruct (W p ltac:(lia)) as [Z F].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (W0:kept env s a k p) by (unfold kept;intros;apply W;lia).
 destruct (IH P A ltac:(lia) R W0 ltac:(intros;apply C;lia)) as [U V].
 destruct (retained _ _ _ _ a k P A ltac:(lia) R W0 U) as [G B].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 set (x:=fst(s p)) in *. pose proof (proj2 (enabled _ _ a H ltac:(lia))) as Y.
 change (distance x a<rank x 8 -> flag x (HumaDutStateNextPool.StateNextPool.enable a)=true) in Y.
 assert (D:rank x 8<=a-tailptr x).
 { apply Z.nlt_ge. intro T. rewrite (Y ltac:(unfold distance;fold (tailptr x);rewrite Z.mod_small by lia;exact T)) in F. discriminate. }
 pose proof (RobTally.range (frees x) 8) as J. change (0<=rank x 8<=8) in J.
 split.
 - intros j I. destruct (Nat.eq_dec j p) as [->|T];[|apply U;lia]. fold x.
   intros (G0&B0&D0&[E|(_&_&E)]).
   + apply (C p ltac:(lia)). exact (conj G0 (conj B0 (conj D0 E))).
   + pose proof (restored _ _ H V). lia.
 - intros q Q. rewrite (SpecClock.tick _ _ _ _ _ L Q (SpecCheckpoint.checked _ Q)).
   unfold tailptr. rewrite (tail _ _ _ _ L),Z. change (MatchDecodeBus.powered (env p)=true) in Z. rewrite Z.
   unfold StateNextPushRank.position. fold x. fold (tailptr x). rewrite Z.mod_small by lia.
   unfold SpecClock.next. destruct (flag x (id (SpecRegister.enable (SpecRegister.row q)))).
   + assert (T:0<=head x<128) by exact (proj1 (PhysicalPc.get d x H 256171 7 863 89 ltac:(vm_compute;auto))).
     pose proof (saved _ _ q H Q ltac:(lia) ltac:(lia)). lia.
   + specialize (V q Q). lia.
Qed.
Lemma excluded init env s p h :
 DutTrace.legal init env s p -> Z.of_nat h<depth (fst(s p)) ->
 (forall k j,(k<j<p)%nat -> ExDivTrace.rst env k=false ->
  kept env s (address (fst(s p)) h) k p -> ~overrun (fst(s j))) ->
 ~CsrPathFreeZero.hole env s p (address (fst(s p)) h).
Proof.
 intros L D C [A [k [K [R W]]]]. set (st:=fst(s p)) in *. set (a:=address st h) in *.
 assert (B:0<=a<128) by (apply Z.mod_pos_bound;lia).
 destruct (retained _ _ _ _ a k L ltac:(lia) K R W (proj1 (step _ _ _ _ a k L ltac:(lia) K R W (fun j J=>C k j J R W)))) as [G T]. fold st in G,T.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (P:0<=head st<128) by exact (proj1 (PhysicalPc.get d st H 256171 7 863 89 ltac:(vm_compute;auto))).
 unfold depth in D. fold (tailptr st) in D. rewrite Z.mod_small in D by lia.
 assert (U:tailptr st<128) by lia. unfold a,address in T. rewrite Z.mod_small in T by lia. lia.
Qed.
Definition guards env s k n :=
 forall t m, WbRobNonzero.allocated_lane s k n t m ->
 forall p, CsrPathFreeOrigin.window env s t m p ->
 forall h,(h<8)%nat -> CsrPathFreeTag.pick (fst(s p)) m h=true ->
 let a:=address (fst(s p)) h in
 (forall q j,(q<j<p)%nat -> ExDivTrace.rst env q=false -> kept env s a q p -> 95<=a -> ~overrun (fst(s j))) /\
 ~StateNextRetiredTag.released_from env s p a 0.
Theorem safe init env s k n :
 DutTrace.legal init env s k -> guards env s k n -> CsrPathFreeRetire.clean env s k n.
Proof.
 intros L G t m Alloc p Window (h&H&Y&D&X).
 destruct (G _ _ Alloc _ Window _ H Y) as [C N].
 pose proof (proj1 Window) as B. pose proof (proj1 (proj1 Alloc)) as T.
 pose proof (WbRobRetained.prefix _ _ _ _ p L ltac:(lia)) as LP.
 destruct X as [X|(q&i&K&Q&R&I&M&Z&W)].
 - exact (excluded _ _ _ _ h LP (proj1 D) (fun k j J R W=>C k j J R W (proj1 X)) X).
 - set (a:=address (fst(s p)) h) in *.
   assert (A:0<=a<128) by (apply Z.mod_pos_bound;lia).
   pose proof (WbRobRetained.prefix _ _ _ _ q LP ltac:(lia)) as U.
   assert (Write: write_back env s a 0 q).
   { apply (proj2 (StateNextPushEvent.write_iff _ _ _ _ _ _ U A)).
     refine (conj R (ex_intro _ i (conj I (conj _ (conj M Z))))).
     apply (proj2 (StateNextReusedTag.on_trace _ _ _ _ i U I)). rewrite Z. exact W. }
   assert (Last:last env s a 0 p q) by exact (conj K (conj (or_intror Write) Q)).
   destruct (StateNextRetiredTag.retired _ _ _ _ a 0 q LP (proj1 (proj2 Window)) A Last Write) as [l Phys].
   apply N. exists q,l. exact (conj Last Phys).
Qed.
End CsrPathFreeRecover.
