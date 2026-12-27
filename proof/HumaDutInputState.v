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
From Huma Require Import HumaDutInputPass.
Module InputState.
Lemma defined_shape s e : DutTrace.defined s e -> HMapStrEmpty s.
Proof.
  unfold DutTrace.defined,DutTrace.signal. destruct (RV.address e);
    intros [v H]; destruct s; try exact I; unfold sfind in H; intuition discriminate.
Qed.
Lemma filtered_shape s ks : HMapStrEmpty s -> HMapStrEmpty (hfilter ks s).
Proof. destruct s; try contradiction; exact (fun _ => I). Qed.
Lemma combined_shape a b :
  HMapStrEmpty a -> HMapStrEmpty b -> HMapStrEmpty (hupds a b).
Proof. destruct a,b; intros; try contradiction; exact I. Qed.
Lemma filtered_lookup s ks k :
  In k ks -> haccessO (hfilter ks s) k = haccessO s k.
Proof.
  intros I. destruct s as [| | |xs]; try reflexivity.
  assert (existsb (fun j => @vid_eqb RV.ids RV.ops k j) ks = true) as K.
  { apply existsb_exists. exists k. now rewrite vid_eqb_refl. }
  cbn [hfilter haccessO]. unfold hfilterStr. induction xs as [|[j x] xs IH]; [reflexivity|].
  cbn [filter fst haccessV]. destruct (@vid_eqb RV.ids RV.ops k j) eqn:E.
  - apply vid_eqb_eq in E. subst j. rewrite K. cbn [haccessV]. now rewrite vid_eqb_refl.
  - destruct (existsb (fun z => @vid_eqb RV.ids RV.ops j z) ks); cbn [haccessV fst]; [rewrite E|]; exact IH.
Qed.
Lemma outside_key a b ks k :
  HMapStrEmpty a -> HMapStrEmpty b -> ~ In k ks ->
  haccessO (hupds a (hfilter ks b)) k = haccessO a k.
Proof.
  intros A B N. destruct a as [| | |xs], b as [| | |ys]; try contradiction; try reflexivity.
  all: assert (Q : ~In k (map fst (hfilterStr ks ys))).
  all: try (intro M; apply in_map_iff in M as [[j v] [E I]];
    apply filter_In in I as [_ F]; cbn [fst] in *; subst j;
    destruct (existsb _ _) eqn:D; [|discriminate];
    apply existsb_exists in D as [j [L X]]; apply vid_eqb_eq in X; subst j; contradiction).
  - cbn [hupds hfilter haccessO]. rewrite <- haccessV_In in Q. destruct (haccessV (hfilterStr ks ys) k); [elim Q;discriminate|reflexivity].
  - cbn [hupds hfilter haccessO]. now rewrite <- haccessV_hbinUStr_no_effect.
Qed.
Lemma state_filtered rows init snapshots j :
  HMapStrEmpty init -> (forall i, (i < j)%nat -> HMapStrEmpty (snd (snapshots i))) ->
  exists b, HMapStrEmpty b /\ DutTrace.state_at rows init snapshots j =
    hfilter (map RV.lhs (DutTrace.regs rows)) b.
Proof.
  intros F. induction j as [|j IH]; intro H; [exists init;auto|].
  destruct (IH ltac:(intros;apply H;lia)) as [b [B E]].
  exists (hupds (DutTrace.state_at rows init snapshots j) (snd (snapshots j))).
  split; [|reflexivity]. apply combined_shape; [rewrite E;now apply filtered_shape|apply H; lia].
Qed.

Lemma initial_input env ins rows outs init snapshots j k :
  HMapStrEmpty init -> HMapStrEmpty env ->
  (forall i, (i < j)%nat -> HMapStrEmpty (snd (snapshots i))) ->
  In k (map RV.lhs ins) -> ~ In k (map RV.lhs (rows++outs)) ->
  let st := hupds (hfilter (map RV.lhs ins) env) (DutTrace.state_at rows init snapshots j) in
  HMapStrEmpty st /\ hfind [HEltVid k] st = hfind [HEltVid k] env.
Proof.
  intros F E S K N st. unfold st. destruct (state_filtered rows init snapshots j F S) as [b [B ->]].
  split; [apply combined_shape; now apply filtered_shape|].
  cbn [hfind hmove]. rewrite outside_key; [now rewrite filtered_lookup|now apply filtered_shape|exact B|].
  intro I. apply N. apply in_map_iff in I as [e [<- M]].
  apply in_map. apply in_or_app. left. now apply filter_In in M as [M _].
Qed.

Lemma compute_shape d xs s :
  HMapStrEmpty s -> HMapStrEmpty (NS.compute d xs s).
Proof.
  revert s. induction xs as [|e xs IH]; intros s S; [exact S|].
  apply IH. unfold NS.write. destruct (NS.val _ _ _); [apply hmergeR_HMapStrEmpty; [exact S|exact I]|exact S].
Qed.
Lemma chain_input clk ins outs ps rows m start t k :
  RV.circuit clk ins outs ps = Some m ->
  unpack_pages ps = Some rows ->
  Forall NS.wf (rows ++ outs) ->
  ~In k (map RV.lhs (rows++outs)) -> HMapStrEmpty (fst start) ->
  chain start (DutTrace.evaluate m) t ->
  HMapStrEmpty (fst t) /\ hfind [HEltVid k] (fst t) = hfind [HEltVid k] (fst start).
Proof.
  intros M R W N B T. induction T as [|s t T [S E] H]; [auto|].
  destruct (InputPass.one_round (@declsVModuleDecl SZ_sz_ops RV.ids RV.ops m) clk ins outs ps rows m s t M R W H) as [_ [ys [P U]]].
  destruct t. cbn [fst] in U |- *. rewrite <- U. split; [now apply compute_shape|].
  rewrite NS.frame by (try exact S; intro I; apply N;
    exact (Permutation_in k (Permutation_map RV.lhs (Permutation_app_head rows (Permutation_sym P))) I)).
  exact E.
Qed.
End InputState.
