From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutLoadCore HumaDutParcels.
Import Bus LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2.
Import WalkPorts.
From Huma Require Import HumaDutCsrAlias HumaDutCsrPrecise HumaDutCsrExact HumaDutCsrEvent.
Module PipelineWalkReverse.
Section Read.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis Act:PhysicalGuard.active st.
Lemma enabled pk nk k pa na a pm nm m pr nr r :
  located pr nr r 1 ->
  row_at cells pm nm = Some (PhysicalGuard.gate m 104581 r) ->
  row_at cells pa na = Some (PhysicalGuard.gate a m 102855) ->
  row_at cells pk nk = Some (PhysicalGuard.mux k a) ->
  flag st r=true -> rd d st k=value 1 1.
Proof.
 intros R M A K F.
 pose proof (tap_bit d st H _ _ _ R) as B. rewrite F in B.
 assert (X:PhysicalGuard.read d st 104581 true) by
   exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 Act)).
 assert (Y:PhysicalGuard.read d st 102855 true) by
   exact (read_at _ _ H 102855 1 50 1 1 ltac:(vm_compute;auto) (proj2 Act)).
 pose proof (gate_and d st H _ _ _ _ _ _ _ M X B) as U.
 pose proof (gate_and d st H _ _ _ _ _ _ _ A U Y) as V.
 apply (compute _ _ H _ _ _ _ _ _ K).
 unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in V.
 rewrite V. reflexivity.
Qed.
Lemma valid j k p n v x:
 located p n k 1 -> row_at outputs 0 j=Some (eqn v (node k)) ->
 DutTrace.signal st k 1 x -> DutTrace.signal st v 1 1 -> x=1.
Proof.
 intros L O [_ X] [_ Y].
 rewrite (CsrAlias.driven H _ _ _ _ _ L O),X in Y. injection Y. auto.
Qed.
Lemma matched p n k j v u w pu nu pw nw width x :
  located pu nu u width -> located pw nw w width ->
  row_at cells p n = Some (eqn k (test (node u) (node w))) ->
  row_at outputs 0 j = Some (eqn v (node k)) ->
  DutTrace.signal st u width x -> DutTrace.signal st v 1 1 -> x=word st w.
Proof.
 intros U W C O X [_ F].
 destruct (typed d st H _ _ _ _ W) as [D [y [B Y]]].
 pose proof (CsrPrecise.comparator d st H _ _ _ _ _ _ _ _ C
   (read_at d st H _ _ _ _ _ U X) (eq_trans D Y) (proj1 X) B) as Z0.
 assert (L:located p n k 1) by (unfold located;rewrite C;split;reflexivity).
 rewrite (CsrAlias.driven H _ _ _ _ _ L O),Z0 in F.
 destruct (Z.eqb_spec x y) as [->|NE];[unfold word;rewrite Y;reflexivity|discriminate F].
Qed.
End Read.
Lemma report st g v:Forall (DutTrace.guarded st) [(g,v)] ->
 DutTrace.signal st g 1 1 -> DutTrace.signal st v 1 1.
Proof. intro X. exact (proj1 (proj1 (Forall_cons_iff _ _ _) X)). Qed.
Theorem fetch init env s k :
 DutTrace.legal init env s k ->
 let st:=fst(s k) in let i:=Slots.slot (env k) in
 PhysicalGuard.active st ->
 (forall n,(6<=n<=11)%nat -> PhysicalEvent.passes st n) ->
 (flag st 100193 = true -> source st i p2v = 1 /\ source st i p2a = word st 100207) /\
 (flag st 100216 = true -> source st i p3v = 1 /\ source st i p3a = word st 100226) /\
 source st i pav = word st 100065 /\ (flag st 100065 = true -> source st i paa = word st 100039).
Proof.
 intros L st i A P.
 destruct (at_edge _ _ _ _ L) as [d H]. destruct (Slots.on_trace _ _ _ _ L) as [_ S0].
 split;[|split;[|split]].
 - intro F. pose proof (enabled d st H A 168 202 334327 163 180 102942 162 50 206663 161 50 100193
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) F) as G.
   split.
   + exact (valid d st H 13 104408 105 105 362359 _ ltac:(vm_compute;auto)
       ltac:(vm_compute;reflexivity) (S0 _ p2v_checked)
       (report st 362358 362359 (P 6%nat ltac:(lia)) (port d st H 12 334327 362358 ltac:(vm_compute;reflexivity) G))).
   + exact (matched d st H 162 51 102947 15 362361 104436 100207 105 106 161 51 32 _
       ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
       (S0 _ p2a_checked) (report st 362360 362361 (P 7%nat ltac:(lia))
        (port d st H 14 334327 362360 ltac:(vm_compute;reflexivity) G))).
 - intro F. pose proof (enabled d st H A 168 203 334326 163 181 102966 162 52 206667 161 52 100216
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) F) as G.
   split.
   + exact (valid d st H 17 104473 105 108 362363 _ ltac:(vm_compute;auto)
       ltac:(vm_compute;reflexivity) (S0 _ p3v_checked)
       (report st 362362 362363 (P 8%nat ltac:(lia)) (port d st H 16 334326 362362 ltac:(vm_compute;reflexivity) G))).
   + exact (matched d st H 162 53 102979 19 362365 104495 100226 105 109 161 53 32 _
       ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
       (S0 _ p3a_checked) (report st 362364 362365 (P 9%nat ltac:(lia))
        (port d st H 18 334326 362364 ltac:(vm_compute;reflexivity) G))).
 - exact (matched d st H 190 101 102996 21 362367 104544 100065 105 111 167 88 1 _
     ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
     (S0 _ pav_checked) (report st 362366 362367 (P 10%nat ltac:(lia))
      (port d st H 20 334309 362366 ltac:(vm_compute;reflexivity)
       (read_at d st H 334309 1 115 28 _ ltac:(vm_compute;auto) (CsrExact.report d st H A))))).
 - intro F. pose proof (enabled d st H A 193 301 334324 191 79 102998 190 102 102997 167 88 100065
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) F) as G.
   exact (matched d st H 191 84 103000 23 362369 104556 100039 105 112 190 107 32 _
       ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
       (S0 _ paa_checked) (report st 362368 362369 (P 11%nat ltac:(lia))
        (port d st H 22 334324 362368 ltac:(vm_compute;reflexivity) G))).
Qed.
End PipelineWalkReverse.
