From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack.
Import Frame NativeStore Pack.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutCsrIrq HumaDutReadRoute.

From Huma Require Import HumaDutReclaim.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutReadZero HumaDutPc.

From Huma Require Import HumaDutExLoadMux HumaDutLdOwnerRead.
From Huma Require Import HumaDutLdOwnerUpdate HumaDutExLoadAgSelect.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdReplay HumaDutNpcDeepLdRotate HumaDutStq.
Module NpcDeepLdFlush.
Import ReadZero NpcDeepLdGate.
Definition replay st q := Z.testbit (word st 331950) q.
Definition waking st q := flag st (id (wake (route q))).
Definition killed st q := flag st (id (kill (route q))).
Definition value_in st q :=
 if replay st q then 2 else if waking st q then word st (id (data (route q)))
 else if killed st q then 0 else if LdOwnerUpdate.allocated st q then 1 else word st (id (earlier (route q))).
Local Opaque route NpcDeepLdState.route NpcDeepLdRotate.bank.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma alive_reset q : 0<=q<64 -> let r:=route q in
 flag st (id (ok r))=negb (flag st 89879 || flag st (id (bad r))) /\
 killed st q=(flag st 89879 || flag st (id (flush r))) /\
 waking st q=(flag st (id (parked r)) && flag st (id (ok r))).
Proof.
 intros Q r. destruct (valid q Q) as (_&_&_&_&P&B&F&_&_&_&_&_&N&D&W&K&_).
 pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as X.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ D X (tap_bit _ _ H _ _ _ B)) as Y.
 split.
 - exact (ReadRoute.bit_value _ _ _ _ (Stq.neg _ _ H
    (Stq.Pin (id (ok r)) (ReadZero.page (ok r)) (idx (ok r))) _ _ N Y)).
 - split;[exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ K X (tap_bit _ _ H _ _ _ F)))|].
   exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ W
    (tap_bit _ _ H _ _ _ P) (tap_bit _ _ H _ _ _ (width_of _ _ _ N)))).
Qed.
Lemma replayed q : 0<=q<64 -> replay st q=true ->
 word st (LdOwnerRead.ff q 24)=5 /\ flag st (id (ok (route q)))=true.
Proof.
 intros Q T. pose proof (NpcDeepLdReplay.ready _ _ _ H Q T) as X.
 destruct (valid q Q) as (F&C&_&W&_&_&_&_&_&_&R&D&N&_).
 pose proof (ArbBus.slice _ _ _ q 1 _ H NpcDeepLdRotate.valid ltac:(lia)
   ltac:(lia) ltac:(rewrite NpcDeepLdRotate.width;lia) F) as V.
 rewrite <-Reclaim.extract in X by lia.
 change (bitSlice (ArbBus.val st NpcDeepLdRotate.bank) q (q+1)=word st (id (ready (route q)))) in V.
 rewrite V in X. change (flag st (id (ready (route q)))=true) in X.
 pose proof (ExLoadAgSelect.equal _ _ H (let z:=rdy_eq (route q) in Stq.Pin (id z) (ReadZero.page z) (idx z)) 4 (op (current (route q))) (RV.lit 4 5) (word st (id (current (route q)))) 5 D
   (PhysicalPc.get _ _ H _ _ _ _ W) ltac:(split;[lia|reflexivity])) as E.
 change (PhysicalGuard.read d st (id (rdy_eq (route q))) (word st (id (current (route q)))=?5)) in E.
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ R E
   (tap_bit _ _ H _ _ _ (width_of _ _ _ N)))),andb_true_iff,Z.eqb_eq,C in X. exact X.
Qed.
Lemma launch q x l : 0<=q<64 -> drives l 4 (VExprCond (hit q) (RV.lit 4 2) (op x)) ->
 atwidth x 4 -> word st (id l)=if replay st q then 2 else word st (id x).
Proof.
 intros Q D A.
 destruct (good_tap _ _ H 1 (t rp 64 q) ltac:(lia)
  ltac:(split;[vm_compute;auto|cbn [t offset size];lia])) as [B T].
 change (0<=bitSlice (word st 331950) q (q+1)<2) in B.
 change (ev d st (hit q)=value 1 (bitSlice (word st 331950) q (q+1))) in T.
 pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ A)) as Z0.
 apply (ExLoadMux.write _ _ H l _ _ (width_of _ _ _ D)).
 apply (compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same.
 - lia.
 - destruct (replay st q);[lia|exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ A))].
 - unfold ev. cbn [evalExpr]. unfold ev in T. rewrite T. unfold op,node,rd in *. cbn [evalExpr]. rewrite Z0.
   unfold replay. rewrite <-Reclaim.extract by lia.
   destruct (ReadZero.bool1 _ B) as [[] ->];reflexivity.
Qed.
Lemma forward q:0<=q<64 -> word st (id (incoming q))=value_in st q.
Proof.
 intro Q. destruct (valid q Q) as (_&_&A&_&_&_&_&T&E&U&_&_&_&_&W&K&L&M&N&P).
 rewrite (launch _ _ _ Q L (width_of _ _ _ M)).
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ 1 (word st (id (earlier (route q)))) P ltac:(lia)
   (tap_bit _ _ H _ _ _ U) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ E)) as X.
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ 0 _ N ltac:(lia)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ K)) ltac:(split;[lia|reflexivity]) X) as Y.
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ (word st (id (data (route q)))) _ M ltac:(lia)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ W)) (PhysicalPc.get _ _ H _ _ _ _ T) Y) as Z0.
 rewrite (ExLoadMux.write _ _ H (post (route q)) _ _ (width_of _ _ _ M) (proj2 Z0)),A. reflexivity.
Qed.
End Circuit.
Theorem clear init env s t q : DutTrace.legal init env s (S t) -> 0<=q<64 ->
 NpcDeepLdWindow.clears (fst (s t)) (fst (s (S t))) q.
Proof.
 intros L Q A. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (alive_reset _ _ H _ Q) as (R&K&W).
 destruct (flag (fst(s t)) 89879) eqn:F;[|reflexivity].
 assert (B:replay (fst(s t)) q=false).
 { destruct (replay _ _) eqn:X;[|reflexivity].
   pose proof (proj2 (replayed _ _ H _ Q X)). rewrite R in H0. discriminate. }
 pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q A)) as X.
 unfold NpcDeepLdState.busy in A.
 change (word (fst(s(S t))) (LdOwnerRead.ff q 24)=word (fst(s t)) (id (incoming q))) in X.
 rewrite X,(forward _ _ H _ Q) in A. unfold value_in in A.
 rewrite B,W,R,K in A. destruct (flag _ _);discriminate.
Qed.
End NpcDeepLdFlush.
