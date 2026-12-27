From Coq Require Import List ZArith Bool Lia Btauto.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutLoadCore HumaDutPipelineLoadExtract
 HumaDutPipelineLoadOffsetData HumaDutPipelineLoadOffsetHit.
Local Open Scope Z_scope.
Module PipelineLoadMerge.
Import LoadLogic PipelineLoadExtract PipelineLoadOffsetData.
Lemma slice x y a b:bitSlice (Z.lor x y) a b=Z.lor (bitSlice x a b) (bitSlice y a b).
Proof. unfold bitSlice. now rewrite Z.shiftr_lor,Z.land_lor_distr_l. Qed.
Lemma low x y n:0<=n -> Z.lor x y mod 2^n=Z.lor (x mod 2^n) (y mod 2^n).
Proof. intro N. rewrite <- !Z.land_ones by lia. apply Z.land_lor_distr_l. Qed.
Lemma sign w x y:0<w<32 -> high w (Z.lor x y)=Z.lor (high w x) (high w y).
Proof.
 intro W. unfold high. rewrite slice.
 assert (B:forall z,bitSlice z (w-1) w=0 \/ bitSlice z (w-1) w=1).
 { intro z. pose proof (bitSlice_bounds (w-1) w z) as T.
   replace (Z.max 0 (w-(w-1))) with 1 in T by lia. lia. }
 destruct (B x) as [->| ->],(B y) as [->| ->];cbn [Z.eqb Z.lor];auto using eq_sym,Z.lor_diag,Z.lor_0_r.
Qed.
Lemma sx_or w x y:0<w<32 -> extend w (Z.lor x y)=Z.lor (extend w x) (extend w y).
Proof.
 intro W. unfold extend,parts. rewrite sign,slice,!low,Z.shiftl_lor by lia.
 apply Z.bits_inj. intro i. rewrite !Z.lor_spec. btauto.
Qed.
Lemma merge op x y:extract op (Z.lor x y)=Z.lor (extract op x) (extract op y).
Proof.
 unfold extract. destruct (op=?3),(op=?4099),(op=?16387),(op=?20483);
   first [apply sx_or;lia|apply slice|reflexivity].
Qed.
Lemma equal op x y:extract op x=extract op y <-> piece op x=piece op y.
Proof.
 unfold extract,piece.
 destruct (Z.eqb_spec op 3) as [->|];[split;[apply PipelineLoadOffsetHit.lower|apply sx];lia|].
 destruct (Z.eqb_spec op 4099) as [->|];[split;[apply PipelineLoadOffsetHit.lower|apply sx];lia|].
 destruct (op=?16387),(op=?20483);reflexivity.
Qed.
Lemma shifted op a x y:extract op (lane (Z.lor x y) a)=
 Z.lor (extract op (lane x a)) (extract op (lane y a)).
Proof. unfold lane. rewrite Z.shiftr_lor,low by lia. apply merge. Qed.
Lemma aggregate op a xs:
 fold_right Z.lor 0 (map (fun z=>extract op (lane z a)) xs)=
 extract op (lane (fold_right Z.lor 0 xs) a).
Proof.
 induction xs as [|x xs IH];cbn [fold_right map].
 - unfold lane. rewrite Z.shiftr_0_l. unfold extract.
   destruct (op=?3),(op=?4099),(op=?16387),(op=?20483);reflexivity.
 - now rewrite IH,shifted.
Qed.
End PipelineLoadMerge.
