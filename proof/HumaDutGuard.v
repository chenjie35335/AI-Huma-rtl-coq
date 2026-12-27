From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
Module PhysicalGuard.
Definition selected := 104581.
Definition running := 102855.
Definition active st := DutTrace.signal st selected 1 1 /\ DutTrace.signal st running 1 1.
Definition typed p n k :=
  match row_at cells p n with
  | Some (RV.Eqn j 1 _ None _) => j = k
  | _ => False end.
Definition gate k a b := eqn k (VExprBinOp VBinBAnd (node a) (node b)).
Definition mux k a := eqn k (VExprCond (node a) (RV.lit 1 1) (RV.lit 1 0)).
Section Frame.
Variables (d st : State).
Hypotheses (C : NS.drivers d st cells) (O : NS.drivers d st outputs)
 (D : forall p n e, row_at cells p n = Some e ->
    NS.declared d (RV.lhs e) /\ DutTrace.defined st e)
 (P : forall p n e, row_at outputs p n = Some e -> NS.declared d (RV.lhs e)).
Definition read k b := wfind d [] st HMapEmpty k = one (Z.b2z b).
Definition is_bit k := exists b, read k b.
Lemma at_bit k p n : typed p n k -> is_bit k.
Proof.
  unfold typed. destruct (row_at cells p n) as [[j w c a e]|] eqn:E; [|contradiction].
  destruct w as [|[i|i|]|]; try contradiction. destruct a; [contradiction|].
  intros ->. destruct (D _ _ _ E) as [[t T] [x [B X]]].
  unfold is_bit,read,wfind,declfind. cbn [hpos]. cbn [RV.lhs] in T.
  rewrite T. change (exists b, sfind k st = one (Z.b2z b)).
  cbn [RV.lhs RV.width] in X,B. rewrite X.
  change (0 <= x < 2) in B. assert (x=0 \/ x=1) as [-> | ->] by lia;
    [exists false|exists true]; reflexivity.
Qed.
Lemma field k b : read k b -> DutTrace.signal st k 1 (Z.b2z b).
Proof.
  unfold read,wfind,declfind. cbn [hpos]. destruct (haccessO d k); [|discriminate].
  intro H. split; [destruct b; cbn;lia|exact H].
Qed.
Lemma computed p n k e b :
  row_at cells p n = Some (eqn k e) ->
  NS.rhs d st (eqn k e) = one (Z.b2z b) -> read k b.
Proof.
  intros R E. pose proof (proj1 (D _ _ _ R)) as L.
  pose proof (NS.driver_value _ _ _ _ _ _ _ C R eq_refl L E) as V.
  destruct L as [t T]. unfold read,wfind,declfind. cbn [hpos].
  cbn [eqn RV.lhs] in T. rewrite T. exact V.
Qed.
Lemma and_pin k a b p n x y :
  row_at cells p n = Some (gate k a b) ->
  read a x -> read b y -> read k (x && y).
Proof.
  intros R A B. apply (computed _ _ _ _ _ R).
  unfold NS.rhs, gate, eqn, RV.resize, RV.cast, node. cbn [RV.rhs evalExpr sfbits].
  unfold read in A,B. rewrite A,B. destruct x,y; reflexivity.
Qed.
Definition requires k (F : Prop) := exists b, read k b /\ (b = true -> F).
Lemma own k : is_bit k -> requires k (DutTrace.signal st k 1 1).
Proof. intros [b B]. exists b. split; [exact B|intros ->; exact (field _ _ B)]. Qed.
Lemma step k a b p n F : row_at cells p n = Some (gate k a b) ->
  requires a F -> is_bit b -> requires k F.
Proof.
  intros R [x [A I]] [y B]. exists (x && y). split; [exact (and_pin _ _ _ _ _ _ _ R A B)|].
  intro H. apply I. now apply andb_true_iff in H as [H _].
Qed.
Lemma final k a p n : row_at cells p n = Some (gate k a running) ->
  requires a (DutTrace.signal st selected 1 1) -> is_bit running ->
  requires k (active st).
Proof.
  intros R [x [A I]] [y B]. exists (x && y). split; [exact (and_pin _ _ _ _ _ _ _ R A B)|].
  intro H. apply andb_true_iff in H as [L ->]. split; [auto|exact (field _ _ B)].
Qed.
Lemma emit g k a p n m :
  row_at cells p n = Some (mux k a) ->
  row_at outputs 0 m = Some (eqn g (node k)) ->
  requires a (active st) -> DutTrace.signal st g 1 1 -> active st.
Proof.
  intros R Q [x [A I]] [_ H]. apply I. destruct x; [reflexivity|].
  assert (B : read k false).
  { apply (computed _ _ _ _ _ R).
    unfold NS.rhs, mux, eqn, RV.resize, RV.cast, node. cbn [RV.rhs evalExpr].
    unfold read in A. now rewrite A. }
  assert (Y : NS.rhs d st (eqn g (node k)) = one 0).
  { unfold NS.rhs, eqn, RV.resize, RV.cast, node. cbn [RV.rhs evalExpr].
    unfold read in B. now rewrite B. }
  pose proof (NS.driver_value _ _ _ _ _ _ _ O Q eq_refl (P _ _ _ Q) Y) as Z.
  change (sfind g st = one 0) in Z. rewrite Z in H. discriminate.
Qed.
Definition reports (p : Z * Z) := DutTrace.signal st (fst p) 1 1 -> active st.
Lemma live : Forall reports (List.concat checker_ports).
Proof.
  pose proof (at_bit 104581 105%nat 113%nat ltac:(vm_compute; reflexivity)) as B104581.
  pose proof (own _ B104581) as G104581.
  pose proof (at_bit 206619 193%nat 302%nat ltac:(vm_compute; reflexivity)) as B206619.
  pose proof (step 206623 104581 206619 196%nat 21%nat _ ltac:(vm_compute;reflexivity) G104581 B206619) as G206623.
  pose proof (at_bit 102855 50%nat 1%nat ltac:(vm_compute; reflexivity)) as B102855.
  pose proof (final 102860 206623 197%nat 60%nat ltac:(vm_compute;reflexivity) G206623 B102855) as G102860.
  pose proof (final 102882 206623 197%nat 61%nat ltac:(vm_compute;reflexivity) G206623 B102855) as G102882.
  pose proof (at_bit 100163 828%nat 783%nat ltac:(vm_compute; reflexivity)) as B100163.
  pose proof (step 206642 104581 100163 828%nat 894%nat _ ltac:(vm_compute;reflexivity) G104581 B100163) as G206642.
  pose proof (final 102891 206642 829%nat 303%nat ltac:(vm_compute;reflexivity) G206642 B102855) as G102891.
  pose proof (at_bit 100179 828%nat 892%nat ltac:(vm_compute; reflexivity)) as B100179.
  pose proof (step 206649 104581 100179 829%nat 301%nat _ ltac:(vm_compute;reflexivity) G104581 B100179) as G206649.
  pose proof (final 102922 206649 829%nat 876%nat ltac:(vm_compute;reflexivity) G206649 B102855) as G102922.
  pose proof (at_bit 100193 161%nat 50%nat ltac:(vm_compute; reflexivity)) as B100193.
  pose proof (step 206663 104581 100193 162%nat 50%nat _ ltac:(vm_compute;reflexivity) G104581 B100193) as G206663.
  pose proof (final 102942 206663 163%nat 180%nat ltac:(vm_compute;reflexivity) G206663 B102855) as G102942.
  pose proof (at_bit 100216 161%nat 52%nat ltac:(vm_compute; reflexivity)) as B100216.
  pose proof (step 206667 104581 100216 162%nat 52%nat _ ltac:(vm_compute;reflexivity) G104581 B100216) as G206667.
  pose proof (final 102966 206667 163%nat 181%nat ltac:(vm_compute;reflexivity) G206667 B102855) as G102966.
  pose proof (final 103830 104581 109%nat 843%nat ltac:(vm_compute;reflexivity) G104581 B102855) as G103830.
  pose proof (at_bit 100065 167%nat 88%nat ltac:(vm_compute; reflexivity)) as B100065.
  pose proof (step 102997 104581 100065 190%nat 102%nat _ ltac:(vm_compute;reflexivity) G104581 B100065) as G102997.
  pose proof (final 102998 102997 191%nat 79%nat ltac:(vm_compute;reflexivity) G102997 B102855) as G102998.
  pose proof (at_bit 100130 247%nat 364%nat ltac:(vm_compute; reflexivity)) as B100130.
  pose proof (step 103048 104581 100130 250%nat 396%nat _ ltac:(vm_compute;reflexivity) G104581 B100130) as G103048.
  pose proof (final 103054 103048 251%nat 342%nat ltac:(vm_compute;reflexivity) G103048 B102855) as G103054.
  pose proof (final 103081 103048 251%nat 343%nat ltac:(vm_compute;reflexivity) G103048 B102855) as G103081.
  pose proof (at_bit 100077 832%nat 203%nat ltac:(vm_compute; reflexivity)) as B100077.
  pose proof (step 103134 104581 100077 832%nat 339%nat _ ltac:(vm_compute;reflexivity) G104581 B100077) as G103134.
  pose proof (final 103140 103134 832%nat 472%nat ltac:(vm_compute;reflexivity) G103134 B102855) as G103140.
  pose proof (final 103155 103134 832%nat 473%nat ltac:(vm_compute;reflexivity) G103134 B102855) as G103155.
  pose proof (at_bit 100103 832%nat 202%nat ltac:(vm_compute; reflexivity)) as B100103.
  pose proof (step 103174 104581 100103 832%nat 337%nat _ ltac:(vm_compute;reflexivity) G104581 B100103) as G103174.
  pose proof (final 103175 103174 832%nat 470%nat ltac:(vm_compute;reflexivity) G103174 B102855) as G103175.
  pose proof (final 103200 103174 832%nat 471%nat ltac:(vm_compute;reflexivity) G103174 B102855) as G103200.
  pose proof (at_bit 100671 821%nat 385%nat ltac:(vm_compute; reflexivity)) as B100671.
  pose proof (step 103720 104581 100671 821%nat 463%nat _ ltac:(vm_compute;reflexivity) G104581 B100671) as G103720.
  pose proof (at_bit 207890 109%nat 878%nat ltac:(vm_compute; reflexivity)) as B207890.
  pose proof (step 103723 103720 207890 821%nat 574%nat _ ltac:(vm_compute;reflexivity) G103720 B207890) as G103723.
  pose proof (final 103724 103723 821%nat 684%nat ltac:(vm_compute;reflexivity) G103723 B102855) as G103724.
  pose proof (final 103726 103720 821%nat 575%nat ltac:(vm_compute;reflexivity) G103720 B102855) as G103726.
  pose proof (at_bit 100689 343%nat 486%nat ltac:(vm_compute; reflexivity)) as B100689.
  pose proof (step 103750 104581 100689 346%nat 498%nat _ ltac:(vm_compute;reflexivity) G104581 B100689) as G103750.
  pose proof (at_bit 207893 109%nat 910%nat ltac:(vm_compute; reflexivity)) as B207893.
  pose proof (step 103751 103750 207893 348%nat 588%nat _ ltac:(vm_compute;reflexivity) G103750 B207893) as G103751.
  pose proof (final 103754 103751 352%nat 406%nat ltac:(vm_compute;reflexivity) G103751 B102855) as G103754.
  pose proof (final 103776 103750 348%nat 589%nat ltac:(vm_compute;reflexivity) G103750 B102855) as G103776.
  pose proof (at_bit 207916 821%nat 607%nat ltac:(vm_compute; reflexivity)) as B207916.
  pose proof (step 103798 104581 207916 821%nat 717%nat _ ltac:(vm_compute;reflexivity) G104581 B207916) as G103798.
  pose proof (final 103804 103798 821%nat 828%nat ltac:(vm_compute;reflexivity) G103798 B102855) as G103804.
  pose proof (at_bit 207943 843%nat 546%nat ltac:(vm_compute; reflexivity)) as B207943.
  pose proof (step 103854 104581 207943 843%nat 583%nat _ ltac:(vm_compute;reflexivity) G104581 B207943) as G103854.
  pose proof (final 103859 103854 843%nat 619%nat ltac:(vm_compute;reflexivity) G103854 B102855) as G103859.
  pose proof (final 103884 103854 843%nat 620%nat ltac:(vm_compute;reflexivity) G103854 B102855) as G103884.
  constructor; [exact (emit 362346 334332 102860 198%nat 94%nat 0%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G102860)|].
  constructor; [exact (emit 362348 334330 102882 198%nat 95%nat 2%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G102882)|].
  constructor; [exact (emit 362350 334329 102891 829%nat 877%nat 4%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G102891)|].
  constructor; [exact (emit 362352 334329 102891 829%nat 877%nat 6%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G102891)|].
  constructor; [exact (emit 362354 334328 102922 830%nat 351%nat 8%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G102922)|].
  constructor; [exact (emit 362356 334328 102922 830%nat 351%nat 10%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G102922)|].
  constructor; [exact (emit 362358 334327 102942 168%nat 202%nat 12%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G102942)|].
  constructor; [exact (emit 362360 334327 102942 168%nat 202%nat 14%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G102942)|].
  constructor; [exact (emit 362362 334326 102966 168%nat 203%nat 16%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G102966)|].
  constructor; [exact (emit 362364 334326 102966 168%nat 203%nat 18%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G102966)|].
  constructor; [exact (emit 362366 334309 103830 115%nat 28%nat 20%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362368 334324 102998 193%nat 301%nat 22%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G102998)|].
  constructor; [exact (emit 362370 334309 103830 115%nat 28%nat 24%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362372 334309 103830 115%nat 28%nat 26%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362374 334323 103054 266%nat 177%nat 28%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103054)|].
  constructor; [exact (emit 362376 334322 103081 266%nat 178%nat 30%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103081)|].
  constructor; [exact (emit 362378 334322 103081 266%nat 178%nat 32%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103081)|].
  constructor; [exact (emit 362380 334309 103830 115%nat 28%nat 34%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362382 334309 103830 115%nat 28%nat 36%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362384 334321 103140 833%nat 86%nat 38%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103140)|].
  constructor; [exact (emit 362386 334320 103155 833%nat 87%nat 40%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103155)|].
  constructor; [exact (emit 362388 334319 103175 833%nat 84%nat 42%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103175)|].
  constructor; [exact (emit 362390 334318 103200 833%nat 85%nat 44%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103200)|].
  constructor; [exact (emit 362392 334318 103200 833%nat 85%nat 46%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103200)|].
  constructor; [exact (emit 362394 334309 103830 115%nat 28%nat 48%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362396 334309 103830 115%nat 28%nat 50%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362398 334309 103830 115%nat 28%nat 52%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362400 334309 103830 115%nat 28%nat 54%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362402 334309 103830 115%nat 28%nat 56%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362404 334309 103830 115%nat 28%nat 58%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362406 334309 103830 115%nat 28%nat 60%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362408 334309 103830 115%nat 28%nat 62%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362410 334309 103830 115%nat 28%nat 64%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362412 334309 103830 115%nat 28%nat 66%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362414 334309 103830 115%nat 28%nat 68%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362416 334309 103830 115%nat 28%nat 70%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362418 334309 103830 115%nat 28%nat 72%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362420 334309 103830 115%nat 28%nat 74%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362422 334309 103830 115%nat 28%nat 76%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362424 334309 103830 115%nat 28%nat 78%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362426 334309 103830 115%nat 28%nat 80%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362428 334309 103830 115%nat 28%nat 82%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362430 334309 103830 115%nat 28%nat 84%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362432 334309 103830 115%nat 28%nat 86%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362434 334309 103830 115%nat 28%nat 88%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362436 334309 103830 115%nat 28%nat 90%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362438 334309 103830 115%nat 28%nat 92%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362440 334309 103830 115%nat 28%nat 94%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362442 334309 103830 115%nat 28%nat 96%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362444 334309 103830 115%nat 28%nat 98%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362446 334309 103830 115%nat 28%nat 100%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362448 334309 103830 115%nat 28%nat 102%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362450 334309 103830 115%nat 28%nat 104%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362452 334309 103830 115%nat 28%nat 106%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362454 334309 103830 115%nat 28%nat 108%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362456 334309 103830 115%nat 28%nat 110%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362458 334309 103830 115%nat 28%nat 112%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362460 334309 103830 115%nat 28%nat 114%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362462 334309 103830 115%nat 28%nat 116%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362464 334309 103830 115%nat 28%nat 118%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362466 334309 103830 115%nat 28%nat 120%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362468 334309 103830 115%nat 28%nat 122%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362470 334314 103724 821%nat 794%nat 124%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103724)|].
  constructor; [exact (emit 362472 334313 103726 821%nat 685%nat 126%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103726)|].
  constructor; [exact (emit 362474 334312 103754 355%nat 546%nat 128%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103754)|].
  constructor; [exact (emit 362476 334311 103776 352%nat 407%nat 130%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103776)|].
  constructor; [exact (emit 362478 334310 103804 821%nat 938%nat 132%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103804)|].
  constructor; [exact (emit 362480 334309 103830 115%nat 28%nat 134%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103830)|].
  constructor; [exact (emit 362482 334308 103859 843%nat 656%nat 136%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103859)|].
  constructor; [exact (emit 362484 334307 103884 843%nat 657%nat 138%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103884)|].
  constructor; [exact (emit 362486 334307 103884 843%nat 657%nat 140%nat ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G103884)|].
  constructor.
Qed.
End Frame.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  Forall (reports (fst (snapshots k))) (List.concat checker_ports).
Proof.
  intros (m & ins & outs & rows & M & I & O & R & _ & _ & Sample).
  pose proof (Sample k (Nat.le_refl k)) as S.
  pose proof (DutTrace.step_from_lfp _ _ _ _ _ _ _ _ S) as Fix.
  pose proof (dut_unique _ _ R O) as N.
  assert (W : Forall NS.wf (rows ++ outs)).
  { apply Forall_app. exact (conj (Shape.pages_wf _ _ R) (Shape.pages_wf _ _ O)). }
  destruct (NS.settled _ _ _ _ _ M I O R W N Fix) as [C Y].
  unfold generated_module, packed_circuit in M. rewrite I,O in M.
  pose proof (circuit_domain _ _ _ _ _ _ M R) as Dom.
  destruct S as [_ [[_ [H _]] _]].
  apply (live _ _ C Y).
  - intros p n e A. pose proof (NS.row_in _ _ _ _ _ R A) as T.
    split; [exact (Dom e (or_introl T))|exact (proj1 (Forall_forall _ _) H e T)].
  - intros p n e A. exact (Dom e (or_intror (NS.row_in _ _ _ _ _ O A))).
Qed.
Theorem disabled start env snapshots k :
  DutTrace.legal start env snapshots k ->
  ~active (fst (snapshots k)) ->
  Forall (DutTrace.guarded (fst (snapshots k))) (List.concat checker_ports).
Proof.
  intros Legal Quiet. apply Forall_forall. intros p InP A.
  exfalso. exact (Quiet (proj1 (Forall_forall _ _) (on_trace _ _ _ _ Legal) p InP A)).
Qed.
End PhysicalGuard.
Print Assumptions PhysicalGuard.disabled.
