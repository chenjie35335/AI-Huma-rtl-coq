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
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import Bus LoadLogic.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutStateNextWindow HumaDutStateNextDepth.
From Huma Require Import HumaDutRobDoneTally.

From Huma Require Import HumaDutCsrPathFreeFire HumaDutStateNextPushRank.
From Huma Require Import HumaDutExDivTrace HumaDutStateNextPushSpan HumaDutStateNextPushIndex
 HumaDutStateNextPoolHistory HumaDutCsrPathFreeZero.
From Huma Require Import HumaDutCsrPathFreeHead.
Module CsrPathFreeHole.
Import CsrPathFreeFire CsrPathFreeHead StateNextWindow StateNextDepth StateNextPushIndex StateNextPushSpan StateNextPoolHistory.
Definition tailptr st:=word st 256300.
Definition crossed st :=
 let bound:=tailptr st+rank st 8 in
 head st<=tailptr st /\ 95<=tailptr st /\ bound<128 /\
 ((flag st 89879=true /\ bound<word st 218442) \/
  (flag st 89879=false /\ flag st 236994=true /\ bound<branch st)).
Lemma normal d st : observed d st -> 95<=tailptr st<128 ->
 head st<=tailptr st -> tailptr st+rank st 8<128 ->
 ~crossed st -> CsrPathFreeHead.advance st<=tailptr st+rank st 8.
Proof.
 intros H T G B U. unfold crossed in U. cbv zeta in U. unfold CsrPathFreeHead.advance.
 destruct (flag st 89879);[destruct (Z.le_gt_cases (word st 218442) (tailptr st+rank st 8));[lia|exfalso;apply U;intuition lia]|].
 destruct (flag st 236994);[destruct (Z.le_gt_cases (branch st) (tailptr st+rank st 8));[lia|exfalso;apply U;intuition lia]|].
 pose proof (bounded _ _ H) as F. unfold depth in F. fold (tailptr st) in F.
 assert (W:0<=head st<128) by exact (proj1 (PhysicalPc.get d st H 256171 7 863 89 ltac:(vm_compute;auto))).
 rewrite Z.mod_small in F by lia.
 pose proof (RobTally.range (used st) 8). pose proof (RobTally.range (frees st) 8). unfold rank in *.
 rewrite Z.mod_small by lia. lia.
Qed.
Theorem retained init env s p a k :
 DutTrace.legal init env s p -> 95<=a<128 -> (k<p)%nat -> ExDivTrace.rst env k=false ->
 kept env s a k p ->
 (forall j,(k<j<p)%nat -> ~crossed (fst(s j))) ->
 let st:=fst(s p) in head st<=tailptr st /\ 95<=tailptr st<=a.
Proof.
 induction p as [|p IH];intros L A K R W C st;[lia|].
 unfold st,tailptr. rewrite (CsrPathFreeHead.step _ _ _ _ L),(tail _ _ _ _ L).
 destruct (Nat.eq_dec k p) as [->|N];[rewrite R;lia|].
 destruct (W p ltac:(lia)) as [Z F]. rewrite Z.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (IH P A ltac:(lia) R ltac:(unfold kept;intros;apply W;lia) ltac:(intros;apply C;lia)) as [G B].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 set (x:=fst(s p)) in *. pose proof (proj2 (enabled _ _ a H ltac:(lia))) as Y.
 change (distance x a<rank x 8 -> flag x (HumaDutStateNextPool.StateNextPool.enable a)=true) in Y.
 assert (D:rank x 8<=a-tailptr x).
 { apply Z.nlt_ge. intro T. rewrite (Y ltac:(unfold distance;fold (tailptr x);rewrite Z.mod_small by lia;exact T)) in F. discriminate. }
 pose proof (normal _ _ H ltac:(lia) G ltac:(lia) (C p ltac:(lia))) as M.
 pose proof (RobTally.range (frees x) 8) as Q. unfold StateNextPushRank.position. fold (tailptr x).
 change (0<=rank x 8<=8) in Q. rewrite Z.mod_small by lia. lia.
Qed.
Lemma excluded init env s p h :
 DutTrace.legal init env s p -> Z.of_nat h<depth (fst(s p)) ->
 (forall k j,(k<j<p)%nat -> ExDivTrace.rst env k=false ->
  kept env s (address (fst(s p)) h) k p -> ~crossed (fst(s j))) ->
 ~CsrPathFreeZero.hole env s p (address (fst(s p)) h).
Proof.
 intros L D C [A [k [K [R W]]]]. set (st:=fst(s p)) in *. set (a:=address st h) in *.
 assert (B:0<=a<128) by (apply Z.mod_pos_bound;lia).
 destruct (retained _ _ _ _ a k L ltac:(lia) K R W (fun j J=>C k j J R W)) as [G T]. fold st in G,T.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (P:0<=head st<128) by exact (proj1 (PhysicalPc.get d st H 256171 7 863 89 ltac:(vm_compute;auto))).
 unfold depth in D. fold (tailptr st) in D. rewrite Z.mod_small in D by lia.
 assert (U:tailptr st<128) by lia. unfold a,address in T. rewrite Z.mod_small in T by lia. lia.
Qed.
End CsrPathFreeHole.
