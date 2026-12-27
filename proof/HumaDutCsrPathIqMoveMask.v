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
From Huma Require Import HumaDutCsrPathPendingMask.
Module CsrPathIqMoveMask.
Import MatchDispatch NpcNextExpect WbRobGroup CsrPathPendingMask.
Definition linkload q g (c:link*link*link) :=
 let u:=fst(fst c) in let v:=snd(fst c) in let w:=snd c in
 eq5 u (kind q) 5 /\ atwidth w 1 /\ both v (e18 q) w /\ lor (load g) u v.
Definition pins := [
 ((L 219862 2 400), (L 219864 17 345), (L 219863 2 431));
 ((L 219902 2 615), (L 219905 18 35), (L 219904 2 646));
 ((L 219943 2 836), (L 219945 18 143), (L 219944 2 867));
 ((L 219984 2 1063), (L 219986 19 44), (L 219985 2 1094));
 ((L 220025 2 1296), (L 220027 19 152), (L 220026 2 1327));
 ((L 220066 3 135), (L 220068 20 59), (L 220067 3 166));
 ((L 220106 3 380), (L 220109 20 167), (L 220108 3 411));
 ((L 220147 3 628), (L 220149 21 72), (L 220148 3 658))].
Lemma linked : Forall2 (fun qg c=>linkload (fst qg) (snd qg) c) (List.combine routes stages) pins.
Proof. do 8 (apply Forall2_cons; [vm_compute;repeat constructor;discriminate|]). constructor. Qed.
Lemma matched r : In r dispatch -> exists q g c f, wired r q /\ certified r q g /\ connected q c /\ linkload q g f.
Proof.
 intro I. revert I. generalize linked CsrPathPendingMask.checked WbRobGroup.checked NpcNextExpect.checked.
 generalize pins pinset stages routes dispatch. intros fs ps xs ys zs D C A B. revert fs ps xs D C A.
 induction B;[contradiction|]. intros [|f fs] [|c cs] [|g gs] D P T J;inversion P;inversion T;subst;inversion D;subst.
 destruct J as [<-|J];[exists y,g,c,f;auto|]. eapply IHB;eauto.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma blocked r q g f :
 wired r q -> certified r q g -> linkload q g f ->
 pick st 5 (f21 r)=3 -> pick st 1 (f6 r)=1 -> B (id (lsb q)) false.
Proof.
 destruct f as [[u v] w].
 intros (X & Y & K & _ & _ & _ & Eq & _)
    (E4 & E5 & E6 & T1 & T2 & N18 & T3 & E19 & S & Fit & Neg & Int & F & L & Z & Sel & LD & O & Q & D)
    (E5'&T&M&R) Class Free.
 rewrite X in Class. rewrite F in Free.
 change (word st (id (kind q))=3) in Class.
 change (word st (id (eliminated g))=1) in Free.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ K) as V.
 pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 5 E5' ltac:(lia) V) as R5.
 pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 18 Eq ltac:(lia) V) as R18.
 rewrite Class in R5,R18.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ M R18 (tap_bit _ _ H _ _ _ T)) as A.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ R R5 A) as Ld.
 pose proof (tap_bit _ _ H _ _ _ L) as W. unfold flag in W. rewrite Free in W.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ Int)) as U.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Sel U (ArbKill.invert _ _ H _ _ _ _ _ Z W)) as J.

 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ O J Ld) as P.
  assert (First:B (id (first g)) false).
  { apply (compute _ _ H _ _ _ _ _ _ Q).
    unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
    destruct (flag st (id (int_op g)));change (B (id (with_load g)) false) in P; unfold PhysicalGuard.read in P; rewrite P; reflexivity. }
  apply (compute _ _ H _ _ _ _ _ _ D).
  unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
  unfold PhysicalGuard.read in First. rewrite First. reflexivity.
Qed.
End Circuit.
Lemma empty d st r : observed d st -> In r dispatch -> pick st 5 (f21 r)=3 ->
 pick st 1 (f6 r)=1 -> pick st 3 (f18 r)=0.
Proof.
 intros H I K E. destruct (matched r I) as (q&g&c&f&W&J&B0&A0).
 pose proof (blocked _ _ H _ _ _ _ W J A0 K E) as O.
 destruct (low _ _ _ _ _ H W B0 ltac:(rewrite K;reflexivity) ltac:(rewrite K;repeat split;reflexivity)) as (Q&T&S).
 destruct W as (_&Y&_&_&_&_&_&_&_&_&_&_&_&_&F&G&M). rewrite Y.
 assert (D:rd d st (id (partial q))=value 3 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ F).
   unfold ev,ReadZero.op,join,node,RV.resize,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in Q,O. rewrite Q,O. reflexivity. }
 assert (A:rd d st (id (high q))=value 3 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
   unfold ev,ReadZero.op,low2,tap_expr,ReadZero.t,join,node,RV.resize,RV.cast. cbn [evalExpr offset key].
   unfold PhysicalGuard.read in T. unfold rd in D. rewrite T,D. reflexivity. }
 assert (Z1:rd d st (id (result q))=value 3 0).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ M).
   unfold ev,ReadZero.op,node,RV.resize,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in S. unfold rd in A. rewrite S,A. reflexivity. }
 rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ M))) in Z1.
 change (word st (id (result q))=0). unfold word. rewrite Z1. reflexivity.
Qed.
End CsrPathIqMoveMask.
