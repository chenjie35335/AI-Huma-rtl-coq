From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutWbRobLanes.
From Huma Require Import HumaDutWbRobLoadFire.
From Huma Require Import HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadPackets
 HumaDutExLoadResponse HumaDutExLoadReplay HumaDutExLoadFinal HumaDutCsrIrq.
Module NpcDeepLdIqLsuGate.
Import ExLoadMux WbRobLanes.
Definition defer c:=let k:=id (valid c) in
 if k=?95664 then L 282513 508 474 else if k=?95621 then L 282537 508 478 else
 if k=?95580 then L 282564 508 482 else L 282591 508 486.
Definition corridor c := let k:=id (valid c) in
 if k=?95664 then ((L 53486 503 33),(L 53487 503 823),(L 53488 504 567),(L 53490 505 488),(L 53491 508 477),(L 53492 510 1174),(L 57568 510 1172)) else
 if k=?95621 then ((L 53479 503 172),(L 53480 503 866),(L 53481 504 609),(L 53482 505 493),(L 53483 508 481),(L 53485 510 1177),(L 57557 510 1175)) else
 if k=?95580 then ((L 53472 503 311),(L 53473 504 25),(L 53474 504 651),(L 53475 505 498),(L 53476 508 485),(L 53477 510 1180),(L 57546 510 1178)) else ((L 53465 503 450),(L 53466 504 198),(L 53467 504 693),(L 53468 505 539),(L 53469 508 525),(L 53470 510 1184),(L 57535 510 1181)).
Definition wired c l :=
 id (address l)=id (out (rob c)) /\ proper 32 (direct (out (deps c)) 32) /\
 atwidth (valid c) 1 /\ atwidth (defer c) 1 /\
 let ' (m,b,g,f,e,p,a):=corridor c in
 drives m 32 (VExprBinOp VBinBAnd (node (id (out (deps c)))) (node 165934)) /\
 drives b 1 (VExprUniOp VUniOr (op m)) /\ drives g 1 (la (node 236994) (op b)) /\
 drives f 1 (VExprBinOp VBinLOr (node 89879) (op g)) /\
 drives e 1 (VExprUniOp VUniNot (op f)) /\ drives p 1 (la (op (valid c)) (op e)) /\
 drives a 1 (VExprUniOp VUniNeg (RV.resize 1 (op (defer c)))) /\
 drives (pulse l) 1 (VExprBinOp VBinBAnd (op p) (op a)).
Lemma pins : Forall2 wired ExLoadPaths.channels (rev lanes).
Proof. do 4 (apply Forall2_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Lemma pin c : In c ExLoadPaths.channels -> exists l,In l lanes /\ wired c l.
Proof.
 intro I. pose proof pins as T. revert I.
 assert (A:forall xs ys,Forall2 wired xs ys -> In c xs -> exists l,In l ys /\ wired c l).
 { intros xs ys U. induction U;[contradiction|].
   intros [<-|B];[exists y;split;[now left|assumption]|].
   destruct (IHU B) as [ll [P W]]. exists ll. split;[now right|exact W]. }
 intro I. destruct (A _ _ T I) as [l [P W]]. exists l. split;[now apply in_rev|exact W].
Qed.
Lemma asserted d st c l :
 observed d st -> wired c l -> flag st (id (valid c))=true -> flag st 89879=false ->
 negb (flag st 236994 && negb (Z.land (word st (id (out (deps c)))) (word st 165934)=?0))=true ->
 flag st (id (defer c))=false -> flag st (id (pulse l))=true.
Proof.
 intros H (_&D&T&U&V0) V X Y W. destruct (corridor c) as [[[[[[m b] g] f] e] p] a]. destruct V0 as (M&B&G&F&E&P&A&O).
 pose proof (ArbKill.conflict _ _ H _ _ _ D M B) as Z0.
 pose proof (logical _ _ H _ _ _ _ _ G (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) Z0) as Z1.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ F (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) Z1) as Z2.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ E Z2) as Z3.
 pose proof (logical _ _ H _ _ _ _ _ P (tap_bit _ _ H _ _ _ T) Z3) as Z4.
 pose proof (tap_bit _ _ H _ _ _ U) as Z5. rewrite W in Z5.
 assert (Z6:PhysicalGuard.read d st (id a) true).
 { apply (compute _ _ H _ _ _ _ _ _ A).
   unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in Z5. rewrite Z5. reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ (gate_and _ _ H _ _ _ _ _ _ _ O Z4 Z6)).
 cbn [pick direct offset key]. rewrite X,V. exact (eq_trans (andb_true_r _) Y).
Qed.
Theorem claims init env s j a c e p :
 DutTrace.legal init env s j -> In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) ->
 let st:=fst(s j) in ExLoadReplay.hit st a c e=true ->
 ExLoadPackets.route st c (fst e)=Some p -> flag st (id (defer c))=false ->
 WbRobLoadFire.claims st (Z.to_nat (pick st 7 (ExLoadResponse.number p))).
Proof.
 intros L I st Hit Route W.
 destruct (pin c (in_combine_l _ _ _ _ I)) as [l [M Y]].
 assert (D:ExLoadFinal.checked st c e).
 { revert I. pose proof (ExLoadFinal.on_trace _ _ _ _ L) as T. fold st in T.
   induction T;[contradiction|]. intros [I|I];[inversion I;subst;assumption|auto]. }
 destruct D as [[V [_ [_ [U [N _]]]]] _].
 unfold ExLoadReplay.hit in Hit. cbv zeta in Hit. rewrite !andb_true_iff in Hit.
 destruct Hit as [[_ [[[F K] _] B]] _]. apply negb_true_iff in F.
 exists l. split;[exact M|]. split.
 - destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H. apply (asserted _ _ _ _ H Y);[rewrite V;exact K|exact F|rewrite U;exact B|exact W].
 - rewrite (proj1 Y),N. unfold ExLoadPackets.chosen. rewrite Route,Z2Nat.id;[reflexivity|].
   unfold pick,ExLoadResponse.number,ExLoadResponse.part. destruct (ExLoadResponse.is_load p);apply bitSlice_bounds.
Qed.
End NpcDeepLdIqLsuGate.
