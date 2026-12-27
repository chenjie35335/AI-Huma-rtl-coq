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

From Huma Require Import HumaDutPtabCount HumaDutMatchFront.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchDecodeBus.
Import MatchFront.
From Huma Require Import HumaDutFrontBalance.
Import MatchDecodeBus.
From Huma Require Import HumaDutFifoOrder.

From Huma Require Import HumaDutFrontOrder HumaDutCacheReply HumaDutIqCount HumaDutIqCountEdge
 HumaDutIqOccupied HumaDutWalkNextIqOrigin.
Module NpcDeepJalFaIqLive.
Definition survives env s t j :=
 forall m,(t<=m<j)%nat -> powered (env m)=true /\ PtabCount.clear (cycle s m)=false.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Import IqCount.
Let st:=cycle s.
Let row:=FifoOrder.row 16 (fun k=>read_ptr (st k)) (fun k=>size (st k)) (WalkIqOrigin.producer s).
Lemma prior j:DutTrace.legal init env s (S j) -> (0<j)%nat ->
 forall i t,row (S j) i t -> (t=j /\ push (st j)=true) \/ (exists n,row j n t /\ clear (st j)=false).
Proof.
 intros L J i t Y.
 assert (D:FifoOrder.item 16 (fun k=>read_ptr (st k)) (fun k=>size (st k)) (WalkIqOrigin.producer s)
   (fun k=>push (st k)) j (i+Z.b2z (take (st j))+(if clear (st j) then size (st j) else 0)) t).
 { refine (FifoOrder.prior 16 (DutTrace.legal init env s)
  (fun k=>read_ptr (st k)) (fun k=>write_ptr (st k)) (fun k=>size (st k))
  (WalkIqOrigin.producer s) (fun k=>powered (env k)) (fun k=>clear (st k))
  (fun k=>push (st k)) (fun k=>take (st k)) ltac:(lia)
  (DutEdge.previous init env s) _ _ (IqCountEdge.transition init env s) _ j L J i t Y).
 - intros k G. destruct (Frame.at_edge _ _ _ _ G) as [d H].
   pose proof (FrontBalance.sizes _ _ H) as (_&I&P).
   pose proof (proj2 (FrontBalance.capacity _ _ _ _ G)) as C.
   split;[change (0<=size (fst(s(S k)))<16);lia|exact (proj1 (IqOccupied.maintained _ _ _ _ G))].
 - intros k q. reflexivity.
 - intros k G. unfold take. rewrite !andb_true_iff,!negb_true_iff,Z.eqb_neq. intros [[_ A] B]. auto. }
 destruct D as [D|(_&P&E)];[|now left].
 right. eexists. split;[exact D|].
 pose proof (proj1 D) as B. pose proof (proj1 (proj1 Y)) as A.
 destruct (clear (st j));[destruct (take _);cbn [Z.b2z] in B;lia|reflexivity].
Qed.
Lemma retained j : DutTrace.legal init env s j -> forall i t, row j i t -> (0<j)%nat ->
 (0<t<j)%nat /\ survives env s t j.
Proof.
 induction j as [|j IH];intros L i t Y J;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (IqCountEdge.transition _ _ _ _ L)) as E.
 change (size (st (S j))=(if powered (env j) then count (st j) else 0)) in E.
 assert (R:powered (env j)=true).
 { pose proof (proj1 Y). destruct (powered _);[reflexivity|lia]. }
 assert (B:(0<j)%nat) by (destruct j;[rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in R;discriminate|lia]).
 destruct (prior j L B _ _ Y) as [[-> V]|(n&T&C)].
 - split;[lia|]. intros m M. assert (m=j) by lia. subst m. split;[exact R|].
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (proj2 (CacheReply.response _ _ H V)).
 - destruct (IH P _ _ T B) as [W F]. split;[lia|]. intros m M.
   destruct (Nat.eq_dec m j) as [->|N];[exact (conj R C)|apply F;lia].
Qed.
Theorem live k r:DutTrace.legal init env s k -> (0<k)%nat -> take (st k)=true -> WalkIqOrigin.source s k=Some r ->
 (0<r<k)%nat /\ survives env s r k /\ PtabCount.clear (st k)=false.
Proof.
 intros L K T O. destruct k as [|j];[lia|].
 pose proof (proj2 (FrontOrder.IqHead _ _ _ _ _ L T O)) as F.
 unfold take in T. rewrite !andb_true_iff,negb_true_iff,negb_true_iff,Z.eqb_neq in T.
 destruct T as [[A C] N]. destruct F as [F|[Z _]];[|exfalso;exact (N (eq_sym Z))].
 destruct (retained _ L _ _ F K) as [Y B]. exact (conj Y (conj B C)).
Qed.
End Trace.
End NpcDeepJalFaIqLive.
