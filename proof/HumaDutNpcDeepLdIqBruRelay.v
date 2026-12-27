From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutInput HumaDutRetire.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutNpcDeepLaunch.

From Huma Require Import HumaDutRobDoneIssueData.

From Huma Require Import HumaDutNpcDeepRelay HumaDutRobDoneIssue HumaDutInput HumaDutRetire.
From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcDeepLdIqBruHeld HumaDutStqFastGate HumaDutStqDataMerge HumaDutNpcNextPacket HumaDutNpcDeepLaunch.
Module NpcDeepLdIqBruRelay.
Import RobIssueData ArbBus RobIssue NpcDeepRelay StqFastGate.
Lemma absent init env s j l :
 DutTrace.legal init env s (S j) ->
 NpcNextPacket.issued (fst(s(S j))) l=true ->
 word (fst(s(S j))) (key l 236618)=0.
Proof.
 intros L C.
 destruct (NpcDeepLaunch.recent _ _ _ _ _ L C) as [R I].
 assert (J:(0<j)%nat).
 { destruct j;[|lia]. destruct L as (a1&a2&a3&a4&_&_&_&_&_&Z&_). discriminate (Retire.unique _ _ _ _ _ R Z). }
 pose proof (NpcDeepLdIqBruHeld.read _ _ _ _ _ (DutEdge.previous _ _ _ _ L) J I) as B.
 set (st:=fst(s j)) in *.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g [G [A D]]].
 pose proof (driven g st _ _ _ _ true G (eq_trans (A _ _ _ Retire.reset_row) (proj2 R))
    (good_packet l) ltac:(destruct l;vm_compute;reflexivity) (eqn_addr l)) as X.

 assert (T:register l 236618 109 1) by (destruct l;vm_compute;repeat constructor;discriminate).
 fold st in H,U. pose proof (fields _ _ _ _ H U X I _ _ _ T ltac:(lia) ltac:(lia) ltac:(lia)) as Z0.
 pose proof (proj1 (ready l)) as D0.
    pose proof (slice d st (fresh l) 108 3 (Some (Tap (channel l) 165 (Some 125)
      (if l then 320 else 296) (if l then 19 else 64))) H D0 ltac:(lia) ltac:(lia)
      ltac:(rewrite fresh_width;lia) ltac:(destruct l;reflexivity)) as V.
    change (StqWrite.cut (val st (fresh l)) 108 3 = StqWrite.cut (word st (channel l)) 125 3) in V.

 rewrite <- (sub _ 108 3 109 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),V,
  (sub _ 125 3 126 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in Z0.
 exact (eq_trans Z0 B).
Qed.
Lemma excluded init env s j a i :
 DutTrace.legal init env s (S j) -> (4<=i<6)%nat ->
 StqDataMerge.hit (fst(s(S j))) a (feed i)=false.
Proof.
 intros L B. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 apply not_true_iff_false. intro Hit. set (st:=fst(s(S j))) in *.
 assert (D:i=4%nat \/ i=5%nat) by lia. destruct D as [->| ->].
 - pose proof (granted _ _ 4 (ReadZero.L 34878 297 814) (ReadZero.L 53166 296 114) (Tap 236647 1 None 849 675)
    a H ltac:(vm_compute;repeat split) Hit) as G.
   pose proof (absent _ _ _ _ true L G) as F. change (word st 236647=0) in F.
   pose proof (CsrIrq.land _ _ H 34878 297 814 53166 236647 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 53166 296 114 ltac:(vm_compute;auto)) (tap_bit _ _ H 236647 849 675 ltac:(vm_compute;auto))) as X.
   apply andb_prop in Hit as [Hit _]. change (flag st 34878=true) in Hit.
   rewrite (ReadRoute.bit_value _ _ _ _ X) in Hit. apply andb_prop in Hit as [_ Hit]. unfold flag in Hit. rewrite F in Hit. discriminate.
 - pose proof (granted _ _ 5 (ReadZero.L 34877 297 808) (ReadZero.L 53144 296 113) (Tap 236618 1 None 849 646)
    a H ltac:(vm_compute;repeat split) Hit) as G.
   pose proof (absent _ _ _ _ false L G) as F. change (word st 236618=0) in F.
   pose proof (CsrIrq.land _ _ H 34877 297 808 53144 236618 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 53144 296 113 ltac:(vm_compute;auto)) (tap_bit _ _ H 236618 849 646 ltac:(vm_compute;auto))) as X.
   apply andb_prop in Hit as [Hit _]. change (flag st 34877=true) in Hit.
   rewrite (ReadRoute.bit_value _ _ _ _ X) in Hit. apply andb_prop in Hit as [_ Hit]. unfold flag in Hit. rewrite F in Hit. discriminate.
Qed.
End NpcDeepLdIqBruRelay.
