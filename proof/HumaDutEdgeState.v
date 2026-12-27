From Coq Require Import List ZArith Bool Lia PrimString Permutation.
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
From Huma Require Import HumaDutInputPass HumaDutInputState HumaDutInput HumaDutFrame.
Module EdgeState.
Import InputState.

(* A bit-vector assignment replaces the entire destination. This remains
   true if the old state had no entry, extra fields or duplicate entries. *)
Lemma scalar_merge xs ys k b :
  haccessV ys k = Some (HMapBits b) ->
  haccessV (hbinUStr1 hupds xs ys) k =
  haccessV (hbinUStr1 (fun _ v => v) xs ys) k.
Proof.
  intro E. induction xs as [|[j v] xs IH]; [reflexivity|].
  cbn [hbinUStr1 haccessV].
  destruct (@vid_eqb RV.ids RV.ops k j) eqn:Y; [|exact IH].
  apply vid_eqb_eq in Y. subst j.
  pose proof (haccessV_find ys k HMapEmpty) as F. rewrite E in F.
  destruct (find _ ys) as [p|]; [rewrite F; now rewrite hupds_bits|reflexivity].
Qed.
Lemma overwrite s u k b :
  HMapStrEmpty s -> HMapStrEmpty u -> hfind [HEltVid k] u = Some (HMapBits b) ->
  hfind [HEltVid k] (hupds s u) = Some (HMapBits b).
Proof.
  intros F G E.
  assert (R : hfind [HEltVid k] (hmergeR s u) = Some (HMapBits b)).
  { now rewrite hmergeR_hfind, E by assumption. }
  destruct s as [| | |xs],u as [| | |ys]; try contradiction; try discriminate; try exact E.
  cbn [hupds hmergeR hfind hmove haccessO] in *.
  destruct (haccessV ys k) as [v|] eqn:V; [|discriminate].
  inversion E; subst. unfold hbinUStr in *. now rewrite haccessV_app, (scalar_merge _ _ _ _ V), <- haccessV_app.
Qed.
Lemma filtered_some s ks k v :
  In k ks -> hfind [HEltVid k] s = Some v ->
  hfind [HEltVid k] (hfilter ks s) = Some v.
Proof. intros M. cbn [hfind hmove]. now rewrite filtered_lookup. Qed.

Lemma frame_register d xs s e :
  NoDup (map RV.lhs xs) -> In e xs ->
  RV.clocked e = true -> HMapStrEmpty s ->
  hfind [HEltVid (RV.lhs e)] (NS.compute d xs s) = hfind [HEltVid (RV.lhs e)] s.
Proof.
  revert s. induction xs as [|x xs IH]; intros s N M C F; [contradiction|].
  inversion N as [|? ? Fresh Rest]; subst.
  change (hfind [HEltVid (RV.lhs e)] (NS.compute d xs (NS.write d s x)) = hfind [HEltVid (RV.lhs e)] s).
  destruct M as [-> | M].
  - unfold NS.write, NS.val. rewrite C. exact (NS.frame _ _ _ _ F Fresh).
  - rewrite IH by (try assumption; exact (compute_shape d [x] s F)).
    apply (NS.frame d [x] _ _ F). cbn [map In]. intros [Q|[]]. apply Fresh. rewrite Q. now apply in_map.
Qed.

Lemma chain_register clk ins outs ps rows m start t e :
  RV.circuit clk ins outs ps = Some m ->
  unpack_pages ps = Some rows ->
  Forall NS.wf (rows ++ outs) -> NoDup (map RV.lhs (rows ++ outs)) ->
  In e rows -> RV.clocked e = true -> HMapStrEmpty (fst start) ->
  chain start (DutTrace.evaluate m) t ->
  HMapStrEmpty (fst t) /\ hfind [HEltVid (RV.lhs e)] (fst t) = hfind [HEltVid (RV.lhs e)] (fst start).
Proof.
  intros M R W N A C B T. induction T as [|s t T [S E] H]; [auto|].
  destruct (InputPass.one_round (@declsVModuleDecl SZ_sz_ops RV.ids RV.ops m)
    clk ins outs ps rows m s t M R W H) as [_ [ys [P U]]].
  destruct t. cbn [fst] in U |- *. rewrite <- U. split; [now apply compute_shape|].
  pose proof (Permutation_NoDup (Permutation_map RV.lhs (Permutation_app_head rows P)) N) as ND.
  rewrite (frame_register _ _ _ _ ND (in_or_app _ _ _ (or_introl A)) C S). exact E.
Qed.
End EdgeState.
