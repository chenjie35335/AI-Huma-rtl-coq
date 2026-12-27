From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus Select.
From Huma Require Import HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutCsrIrq HumaDutMatchFront.
From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutPtabCount.

From Huma Require Import HumaDutReadTree HumaDutTrapPriority HumaDutResult HumaDutRobFlags.
Module CacheFlush.
Import MatchDecodeBus MatchFront Result.
Lemma capture init env s j k p n a q m (e:VExpr) (valbit:State->bool) :
 DutTrace.legal init env s (S j) ->
 row_at cells p n=Some (EdgeRetire.register k 1 a) ->
 row_at cells q m=Some (assignment a 1 (VExprCond (node 2) e (RV.lit 1 0))) ->
 (forall d st,observed d st -> good d st 1 e (Z.b2z (valbit st))) ->
 flag (cycle s (S j)) k=(powered (env j) && valbit (cycle s j)).
Proof.
 intros L C A W. destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H Z0]].
 destruct (DutEdge.at_edge _ _ _ _ L) as [g [G U]].
 pose proof (ReadTree.select_bit _ _ H _ _ _ _ _ _ _ _ false A Z0 (W _ _ H)
   ltac:(split;[cbn;lia|reflexivity])) as V.
 change (flag (cycle s (S j)) k=(if powered (env j) then valbit (cycle s j) else false)).
 unfold cycle,flag,word at 1. rewrite (EdgeRetire.capture _ _ _ _ _ _ _ _ q m G U C
   ltac:(unfold located;rewrite A;split;reflexivity) ltac:(lia)).
 exact (ReadRoute.bit_value _ _ _ _ V).
Qed.
Lemma clear d st : observed d st ->
 PtabCount.clear st=(flag st 260323 || flag st 260571).
Proof.
 intro H. exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor d st H 158743 14 108 260323 260571 _ _
  ltac:(vm_compute;reflexivity) (tap_bit _ _ H 260323 865 1264 ltac:(vm_compute;auto))
    (tap_bit _ _ H 260571 866 8 ltac:(vm_compute;auto)))).
Qed.
Theorem later init env s j : DutTrace.legal init env s (S j) ->
 powered (env j)=true -> PtabCount.clear (cycle s (S j))=false -> flag (cycle s j) 158767=false.
Proof.
 intros L E B. destruct (Frame.at_edge _ _ _ _ L) as [d H]. rewrite (clear d (cycle s (S j)) H),orb_false_iff in B.
 pose proof (capture _ _ _ _ 260571 866 8 331044 365 315 (node 158767) (fun st=>flag st 158767)
  L ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
  (fun d st G=>ReadTree.good_bit _ _ _ _ (tap_bit d st G 158767 361 13 ltac:(vm_compute;auto)))) as X.
 rewrite E in X. exact (eq_trans (eq_sym X) (proj2 B)).
Qed.
Theorem fence init env s j : DutTrace.legal init env s (S j) ->
 PtabCount.clear (cycle s (S j))=false -> flag (cycle s (S j)) 260320=false.
Proof.
 intros L B. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite (clear d (cycle s (S j)) H),orb_false_iff in B.
 pose proof (capture _ _ _ _ 260323 865 1264 331213 295 218 (node 158387) (fun st=>flag st 158387)
  L ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
  (fun d st G=>ReadTree.good_bit _ _ _ _ (tap_bit d st G 158387 288 204 ltac:(vm_compute;auto)))) as X.
 rewrite (capture _ _ _ _ 260320 865 1261 331203 302 531 (tap_expr 1 (Tap 89888 12 (Some 10) 297 954))
  (fun st=>bitSlice (word st 89888) 10 11 =? 1) L ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)).
 2:{ intros e st G. split;[destruct (_ =? _);cbn;lia|].
     exact (RobFlags.bit_at e st G (Tap 89888 12 (Some 10) 297 954) ltac:(vm_compute;repeat constructor;discriminate)). }
 rewrite (proj1 B) in X. destruct (powered _);[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [e G].
 set (st:=cycle s j) in *.
 pose proof (RobFlags.either e st G (P 158387 288 204) (node 89879) (node 236994) _ _
   ltac:(vm_compute;reflexivity) (tap_bit _ _ G 89879 287 110 ltac:(vm_compute;auto))
     (tap_bit _ _ G 236994 849 1022 ltac:(vm_compute;auto))) as D.
 change (false=flag st 158387) in X. pose proof (ReadRoute.bit_value _ _ _ _ D) as K. change (flag st 158387=(flag st 89879 || flag st 236994)) in K. rewrite K in X.
 rewrite (TrapPriority.encoded e st G). destruct (flag st 89879);[discriminate|].
 unfold TrapPriority.select. assert (Z0:forall x,TrapPriority.masked x 0=0).
 { intro x. unfold TrapPriority.masked. change (TrapPriority.clip (Z.land (x mod 4096 mod 4096) 0)=0).
   rewrite Z.land_0_r. reflexivity. }
 rewrite Z0. reflexivity.
Qed.
End CacheFlush.
