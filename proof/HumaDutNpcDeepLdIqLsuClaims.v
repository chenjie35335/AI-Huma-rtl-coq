From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobStep HumaDutWbRobKeep HumaDutWbRobEdge.
From Huma Require Import HumaDutWbRobLanes.
From Huma Require Import HumaDutWbRobLoadRows HumaDutWbRobLoadFire HumaDutWbRobCapture.
Module NpcDeepLdIqLsuClaims.
Import WbRobMask WbRobStep WbRobRest WbRobKeep WbRobLoadFire WbRobLanes.
Local Notation net := (row_at cells).
Definition low u:=List.In (id (filter_bits u)) [89699;89713;89727;89742].
Definition head ts := firstn 4 (suffix ts).
Lemma front n : (n<128)%nat -> map select_load (head (WbRobEdge.entry n))=lanes /\
 Forall low (head (WbRobEdge.entry n)).
Proof.
 intro N.
 assert (A:map (fun u=>id (filter_bits u)) (head (WbRobEdge.entry n))=[89699;89713;89727;89742]).
 { assert (M:map (fun t=>map (fun u=>id (filter_bits u)) (head t)) WbRobEdge.tails =
      List.repeat [89699;89713;89727;89742] 128) by (vm_compute;reflexivity).
   pose proof (f_equal (fun l=>nth_error l n) M) as X. cbv beta in X.
   rewrite nth_error_map,(nth_error_nth' WbRobEdge.tails WbRobEdge.dummy N),nth_error_repeat in X by exact N.
   exact (f_equal (fun y=>match y with Some z=>z|None=>[] end) X). }
 split.
 - unfold select_load. change (map (fun u:WbRobRest.event =>
   (fun m=>nth (if m=?89699 then 0 else if m=?89713 then 1 else if m=?89727 then 2 else 3)
    lanes (hd (Load (L 0 0 0) (L 0 0 0) 0) lanes)) (id (filter_bits u))) (head (WbRobEdge.entry n)) = lanes).
   rewrite <-map_map,A. reflexivity.
 - apply Forall_forall. intros x B. unfold low. rewrite <-A. apply in_map_iff. exists x;auto.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma mask u : low u -> Z.testbit (word st (id (filter_bits u))) 0=false.
Proof.
 intros L0.
 assert (M:exists p,drives (L (id (filter_bits u)) 0 p) 3 (VExprUniOp VUniNeg (RV.resize 3 (RV.lit 3 1)))).
 { destruct L0 as [<-|[<-|[<-|[<-|[]]]]].
   - exists 336%nat. vm_compute;reflexivity.
   - exists 337%nat. vm_compute;reflexivity.
   - exists 338%nat. vm_compute;reflexivity.
   - exists 339%nat. vm_compute;reflexivity. }
 destruct M as [p D]. assert (B:rd d st (id (filter_bits u))=value 3 6).
 { apply (compute _ _ H _ _ _ _ _ _ D). reflexivity. }
 rewrite (proj1 (typed d st H 0 p (id (filter_bits u)) 3 (width_of (L (id (filter_bits u)) 0 p) 3 _ D))) in B.
 unfold word. rewrite B. reflexivity.
Qed.
Lemma fire n u : (n<128)%nat -> WbRobLanes.checked net n u -> low u ->
 flag st (id (pulse (select_load u)))=true ->
 word st (id (address (select_load u)))=Z.of_nat n ->
 flag st (id (change_en u))=true.
Proof.
 intros N X V A Y.
 assert (B:id (filter_bits u)<?89756=true) by (apply Z.ltb_lt;destruct V as [<-|[<-|[<-|[<-|[]]]]];lia).
 unfold WbRobLanes.checked in X. rewrite B in X. destruct X as [D G].
 destruct (WbRobLoadFire.valid u) as [_ [W P]].
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ G
   (tap_bit d st H _ _ _ P) (compare d st H _ _ _ D W N))),A,Y,Z.eqb_refl. reflexivity.
Qed.
Lemma clear l us z : later net l us z -> atwidth l 7 ->
 forall u,In u us -> low u -> flag st (id (change_en u))=true -> done st z.
Proof.
 revert l. induction us as [|u us IH];[intros l _ _ v I;contradiction|].
 intros l [[T [M [D [F O]]]] P] R v V B A. pose proof (width_of _ _ _ O) as U.
 destruct V as [<-|V];[|exact (IH _ P U v V B A)].
 apply (all_ports _ _ H _ _ _ P U).
  destruct (joined _ _ H _ _ _ (mask_value _ _ H _ _ _ M R D) F) as [y [Y K]].
  pose proof (tap_bit d st H _ _ _ T) as B1.
  destruct (LoadLogic.mux d st H _ _ _ 7 _ _ _ _ _ _ O ltac:(lia) B1 Y
    (PhysicalPc.get _ _ H _ _ _ _ R)) as [_ V].
  change (rd d st (id (out (port u))) = value 7
    (if flag st (id (change_en u)) then y else word st (id l))) in V.
  rewrite (proj1 (typed d st H _ _ _ _ U)) in V.

 unfold done. cbn [pending]. unfold word at 1. rewrite V,A.
 change (Z.testbit (bitSlice y 4 7) 0=false). rewrite K,Z.land_spec,(mask _ B),andb_false_r. reflexivity.
Qed.
End Circuit.
Theorem ready init env s j n :
 DutTrace.legal init env s (S j) -> (n<128)%nat ->
 WbRobEdge.replaced (fst(s j)) n=false -> claims (fst(s j)) n -> WbRobEdge.ready (fst(s(S j))) n.
Proof.
 intros L N R [a [I [A E]]].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (front _ N) as [Y W]. rewrite <-Y in I. apply in_map_iff in I as (u&<-&V).
 pose proof (proj1 (Forall_forall _ _) W u V) as Low.
 assert (J:In u (suffix (WbRobEdge.entry n))).
 { unfold head in V. rewrite <- (firstn_skipn 4 (suffix (WbRobEdge.entry n))). apply in_or_app;auto. }
 pose proof (fire _ _ H _ _ N (WbRobLoadRows.member _ _ N J) Low A E) as G.
 pose proof (WbRobEdge.physical n N) as Z0.
 pose proof (WbRobCapture.outcome _ _ _ _ _ _ L Z0) as X.
 cbv zeta in X. unfold WbRobEdge.replaced in R. unfold WbRobEdge.ready. rewrite X,R.
 destruct (flag (fst(s j)) PhysicalGuard.running);[|reflexivity].
 exact (clear _ _ H _ _ _ (proj1 (proj2 (proj2 Z0))) (proj1 (proj2 Z0)) u J Low G).
Qed.
End NpcDeepLdIqLsuClaims.
