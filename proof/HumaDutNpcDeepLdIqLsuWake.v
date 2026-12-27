From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadPackets
 HumaDutExLoadResponse HumaDutExLoadReplay HumaDutExLoadFinal HumaDutCsrIrq.
From Huma Require Import HumaDutExLoadMeta HumaDutExLoadPort HumaDutExLoadQueue
 HumaDutExLoadObserver HumaDutStqFastTypeQBWakeBroadcast.
From Huma Require Import HumaDutNpcDeepLdIqLsuPins HumaDutWbRobCommit.
Module NpcDeepLdIqLsuWake.
Import ExLoadMux ExLoadPort StqFastTypeQBWakeBroadcast NpcDeepLdIqLsuPins.
Lemma enabled d st c e r i :
 observed d st -> wired i r c e -> flag st (id (live (lane i)))=true ->
 let w:=outer (bank r) in
 flag st (id (ExLoadQueue.live_in (snd e)))=true /\ flag st (id(ld c))=true /\
 flag st 89879=false /\ (pick st 1 (t w 185 68)=?1)=false /\
 negb (flag st 236994 && negb (Z.land (pick st 32 (t w 185 145)) (word st 165934)=?0))=true.
Proof.
 intros H (_&_&_&_&_&_&M&D&X&S&P&N&O&L&A&B&C&E&F&G&J&K&Y&Z0&T) V w.
 destruct (good_tap _ _ H 1 _ ltac:(lia) M) as [U W].
 assert (R:ev d st (tap_expr 1 (t w 185 68))=value 1 (Z.b2z (pick st 1 (t w 185 68)=?1))).
 { fold w in U,W. rewrite W. destruct (bool1 _ U) as [b ->]. destruct b;reflexivity. }
 assert (Q:PhysicalGuard.read d st (id(nofault r)) (negb (pick st 1 (t w 185 68)=?1))).
 { apply (compute _ _ H _ _ _ _ _ _ G). fold w. unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in R. rewrite R.
   destruct (pick st 1 (t w 185 68)=?1);reflexivity. }
 pose proof (ArbKill.conflict _ _ H _ _ _ D J K) as Q0.
 pose proof (logical _ _ H _ _ _ _ _ Y (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) Q0) as Q1.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ Z0 Q1) as Q2.
 pose proof (ArbKill.invert _ _ H 94423 288 74 89879 _ ltac:(vm_compute;auto)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))) as Q3.
 pose proof (tap_bit _ _ H _ _ _ X) as X0.
 pose proof (logical _ _ H _ _ _ _ _ A X0 (tap_bit _ _ H _ _ _ S)) as A0.
 pose proof (logical _ _ H _ _ _ _ _ B A0 (tap_bit _ _ H _ _ _ P)) as A1.
 pose proof (logical _ _ H _ _ _ _ _ C A1 Q) as A2.
 pose proof (logical _ _ H _ _ _ _ _ E A2 (tap_bit _ _ H _ _ _ N)) as A3.
 pose proof (logical _ _ H _ _ _ _ _ F A3 Q3) as A4.
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ T A4 Q2)) in V.
 rewrite !andb_true_iff, !negb_true_iff in V.
 destruct V as [[[[[[X1 _] _] U1] _] U2] U3].
 split;[exact X1|]. split;[|exact (conj U2 (conj U1 (proj2 (negb_true_iff _) U3)))].
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ L X0 (tap_bit _ _ H _ _ _ O))), X1. reflexivity.
Qed.
Lemma hit init env s j v c e r i :
 DutTrace.legal init env s j -> DutTrace.signal (env j) reset_n_id 1 1 -> v<>0 ->
 In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) -> wired i r c e ->
 flag (fst(s j)) (id (live (lane i)))=true -> pick (fst(s j)) 7 (tag (lane i))=v ->
 ExLoadReplay.hit (fst(s j)) v c e=true.
Proof.
 intros L R NZ I W F T.
 destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
 destruct (enabled _ _ _ _ _ _ H W F) as (X&D&K&B&Y).
 destruct W as (_&M&A&G&P&Z0&_). rewrite Z0 in T.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ A) as Addr.
 pose proof (ExLoadMeta.access _ _ H _ _ M U (proj1 Addr) (proj2 Addr)) as Read.
 assert (O:exists y,ExLoadObserver.metadata (fst(s j)) e y).
 { pose proof (in_combine_r _ _ _ _ I) as J. clear -J L. revert J.
   pose proof (ExLoadObserver.on_trace _ _ _ _ L) as Q.
   induction Q;[contradiction|]. intros [<-|J];[now exists y|apply IHQ;exact J]. }
 destruct O as [y [_ [E _]]]. unfold ExLoadQueue.address in E. rewrite X,<-G,<-Read in E.
 unfold ExLoadReplay.hit,ExLoadPackets.chosen,ExLoadPackets.route,active.
 rewrite (WbRobCommit.running _ _ _ _ L R),D,K.
 unfold ExLoadResponse.target_tag,ExLoadResponse.blocked,ExLoadResponse.masked,ExLoadResponse.preg,ExLoadResponse.depends,ExLoadResponse.part.
 rewrite P. cbn [pick ReadZero.t key offset] in T,Y,B |- *. rewrite E,B,T,Y.
 rewrite (proj2 (Z.eqb_neq _ _) NZ),Z.eqb_refl. reflexivity.
Qed.
End NpcDeepLdIqLsuWake.
