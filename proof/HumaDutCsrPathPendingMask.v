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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutMatchDispatch HumaDutNpcNextExpect HumaDutNpcNextCond HumaDutCsrIrq.
From Huma Require Import HumaDutWbRobGroup.
From Huma Require Import HumaDutWbRobIssue.
From Huma Require Import HumaDutWbRobClass.
Module CsrPathPendingMask.
Import MatchDispatch NpcNextExpect WbRobGroup.
Definition connected q (c:link*link*link) :=
 let u:=fst(fst c) in let v:=snd(fst c) in let w:=snd c in
 eq5 u (kind q) 6 /\ atwidth v 1 /\ both w (e18 q) v /\ lor (store q) u w.
Definition pinset := [
 (L 219866 2 401,L 219867 2 432,L 219868 17 346);
 (L 219907 2 616,L 219908 2 647,L 219909 18 36);
 (L 219948 2 837,L 219949 2 868,L 219950 18 144);
 (L 219988 2 1064,L 219990 2 1095,L 219991 19 45);
 (L 220029 2 1297,L 220030 2 1328,L 220031 19 153);
 (L 220070 3 136,L 220071 3 167,L 220072 20 60);
 (L 220111 3 381,L 220112 3 412,L 220113 20 168);
 (L 220152 3 629,L 220153 3 659,L 220154 21 73)].
Lemma checked : Forall2 connected routes pinset.
Proof. do 8 (apply Forall2_cons; [vm_compute;repeat constructor;discriminate|]). constructor. Qed.
Lemma paired r : In r dispatch -> exists q g c, wired r q /\ certified r q g /\ connected q c.
Proof.
 intro I. revert I. generalize checked WbRobGroup.checked NpcNextExpect.checked.
 generalize pinset stages routes dispatch. intros ps xs ys zs C A B. revert ps xs C A.
 induction B;[contradiction|]. intros [|c cs] [|g gs] P T J;inversion P;inversion T;subst.
 destruct J as [<-|J];[exists y,g,c;auto|]. eapply IHB;eauto.
Qed.
Lemma low d st r q c : observed d st -> wired r q -> connected q c ->
 control (pick st 5 (f21 r))=false -> standard (pick st 5 (f21 r)) ->
 PhysicalGuard.read d st (id (set1 q)) false /\ PhysicalGuard.read d st (id (store q)) false /\
 PhysicalGuard.read d st (id (sc q)) false.
Proof.
 destruct c as [[u v] w].
 intros H (X&Y&K&E4&E1&E2&E18&P&J&D&U&A&C&_) (E6&B&T&S) V (_&_&R6'&R18'&_).
 rewrite X in V,R6',R18'. change (control (word st (id (kind q))) = false) in V.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ K) as Z0.
 pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 4 E4 ltac:(lia) Z0) as R4.
 pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 1 E1 ltac:(lia) Z0) as R1.
 pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 2 E2 ltac:(lia) Z0) as R2.
 pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 6 E6 ltac:(lia) Z0) as R6.
 pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 18 E18 ltac:(lia) Z0) as R18.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ P R4 R1) as B1.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ J B1 R2) as B2.
 unfold control in V. rewrite V in B2.
 change ((word st (id (kind q)) =? 6)=false) in R6'.
 change ((word st (id (kind q)) =? 18)=false) in R18'.
 rewrite R6' in R6. rewrite R18' in R18.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T R18 (tap_bit _ _ H _ _ _ B)) as R.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ S R6 R) as M.
 exact (conj (CsrIrq.lor _ _ H _ _ _ _ _ _ _ U B2 M)
    (conj M (CsrIrq.land _ _ H _ _ _ _ _ _ _ C R18 (tap_bit _ _ H _ _ _ A)))).
Qed.
Lemma exact_mask d st r : observed d st -> In r dispatch -> normal st r ->
 control (pick st 5 (f21 r))=false -> pick st 3 (f18 r)=1.
Proof.
 intros H I N V. destruct (paired r I) as (q&g&c&W&J&B).
 pose proof (WbRobIssue.activated _ _ H _ _ _ W J N) as O.
 destruct (low _ _ _ _ _ H W B V (proj1 N)) as (Q&T&S).
 destruct W as (_&Y&_&_&_&_&_&_&_&_&_&_&_&_&F&G&M). rewrite Y.
 assert (D:rd d st (id (partial q))=value 3 1).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ F).
   unfold ev,ReadZero.op,join,node,RV.resize,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in Q,O. rewrite Q,O. reflexivity. }
 assert (A:rd d st (id (high q))=value 3 1).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
   unfold ev,ReadZero.op,low2,tap_expr,ReadZero.t,join,node,RV.resize,RV.cast. cbn [evalExpr offset key].
   unfold PhysicalGuard.read in T. unfold rd in D. rewrite T,D. reflexivity. }
 assert (Z1:rd d st (id (result q))=value 3 1).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ M).
   unfold ev,ReadZero.op,node,RV.resize,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in S. unfold rd in A. rewrite S,A. reflexivity. }
 rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ M))) in Z1.
 change (word st (id (result q))=1). unfold word. rewrite Z1. reflexivity.
Qed.
End CsrPathPendingMask.
