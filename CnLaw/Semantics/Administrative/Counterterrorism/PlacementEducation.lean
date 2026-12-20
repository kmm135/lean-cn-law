import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反恐怖主义法》安置教育的评估、解除与监督
2015-12-27 通过，2016-01-01 施行；仅核对 2018-04-27 修正并于当日施行的文本。
第 30 条全文四款。原文与北京市人民政府法规库、正义网刊载文本逐字一致。
http://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201912/t20191211_1055941.html

每次查询同一被安置教育人员、同一安置教育决定和同一年度评估。
被安置教育人身份、评估结论、法院决定和检察监督各自独立核定，不相互推定。
FactStatus 保留未核事实；年度为连续整年序，不折算实际日历。
本模块只核验第 30 条明示的解除触发条件，不认定该条是否完备，也不推导立法定性。
-/
namespace CnLaw.Semantics.Counterterrorism.PlacementEducation
open CnLaw CnLaw.Organization

@[legal_source] def art30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_060", "2018-04-27", 30, "1"⟩
  quotation := "对恐怖活动罪犯和极端主义罪犯被判处徒刑以上刑罚的，监狱、看守所应当在刑满释放前根据其犯罪性质、情节和社会危害程度，服刑期间的表现，释放后对所居住社区的影响等进行社会危险性评估。进行社会危险性评估，应当听取有关基层组织和原办案机关的意见。经评估具有社会危险性的，监狱、看守所应当向罪犯服刑地的中级人民法院提出安置教育建议，并将建议书副本抄送同级人民检察院。"

@[legal_source] def art30p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_060", "2018-04-27", 30, "2"⟩
  quotation := "罪犯服刑地的中级人民法院对于确有社会危险性的，应当在罪犯刑满释放前作出责令其在刑满释放后接受安置教育的决定。决定书副本应当抄送同级人民检察院。被决定安置教育的人员对决定不服的，可以向上一级人民法院申请复议。"

@[legal_source] def art30p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_060", "2018-04-27", 30, "3"⟩
  quotation := "安置教育由省级人民政府组织实施。安置教育机构应当每年对被安置教育人员进行评估，对于确有悔改表现，不致再危害社会的，应当及时提出解除安置教育的意见，报决定安置教育的中级人民法院作出决定。被安置教育人员有权申请解除安置教育。"

@[legal_source] def art30p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_060", "2018-04-27", 30, "4"⟩
  quotation := "人民检察院对安置教育的决定和执行实行监督。"

/-! ## 一、第 30 条第 1 款：社会危险性评估与安置教育建议 -/

/-- 评估主体为监狱、看守所，评估时点为刑满释放前。 -/
@[legal_model] def assessmentDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "对被判处徒刑以上刑罚的恐怖活动罪犯和极端主义罪犯，监狱、看守所应当在刑满释放前进行社会危险性评估。"
     scopeNote := "只核评估义务的三个要件，不评价评估内容是否充分。"
     externalFacts := ["是否恐怖活动罪犯或极端主义罪犯且被判处徒刑以上刑罚、评估主体是否为监狱或看守所、评估是否在刑满释放前作出。"] },
    fun offender institution beforeRelease =>
      (offender.and institution).and beforeRelease⟩

theorem assessmentDuty_iff (o i b : FactStatus) :
    assessmentDuty.expected o i b = .established ↔
      o = .established ∧ i = .established ∧ b = .established := by
  cases o <;> cases i <;> cases b <;> decide

theorem assessmentDuty_negated_iff (o i b : FactStatus) :
    assessmentDuty.expected o i b = .negated ↔
      o = .negated ∨ i = .negated ∨ b = .negated := by
  cases o <;> cases i <;> cases b <;> decide

/-- 评估应当听取有关基层组织和原办案机关的意见。 -/
@[legal_model] def hearingDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "进行社会危险性评估，应当听取有关基层组织和原办案机关的意见。"
     scopeNote := "两类意见来源各自核；不把已听取一方意见推定为已听取另一方。"
     externalFacts := ["是否已听取有关基层组织的意见、是否已听取原办案机关的意见。"] },
    fun grassroots originalAgency => grassroots.and originalAgency⟩

theorem hearingDuty_iff (g a : FactStatus) :
    hearingDuty.expected g a = .established ↔ g = .established ∧ a = .established := by
  cases g <;> cases a <;> decide

theorem hearingDuty_negated_iff (g a : FactStatus) :
    hearingDuty.expected g a = .negated ↔ g = .negated ∨ a = .negated := by
  cases g <;> cases a <;> decide

/-- 经评估具有社会危险性的，监狱、看守所应当向罪犯服刑地的中级人民法院提出安置教育建议。 -/
@[legal_model] def recommendationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "经评估具有社会危险性的，监狱、看守所应当向罪犯服刑地的中级人民法院提出安置教育建议。"
     scopeNote := "只核建议义务；是否作出安置教育决定由第 2 款另核。"
     externalFacts := ["评估是否认定具有社会危险性、建议主体是否为监狱或看守所、接受建议的法院是否为罪犯服刑地的中级人民法院。"] },
    fun dangerous institution court =>
      if dangerous = .negated then .negated
      else (dangerous.and institution).and court⟩

theorem recommendationDuty_iff (d i c : FactStatus) :
    recommendationDuty.expected d i c = .established ↔
      d = .established ∧ i = .established ∧ c = .established := by
  cases d <;> cases i <;> cases c <;> decide

theorem recommendationDuty_negated_iff (d i c : FactStatus) :
    recommendationDuty.expected d i c = .negated ↔
      d = .negated ∨ i = .negated ∨ c = .negated := by
  cases d <;> cases i <;> cases c <;> decide

/-- 建议书副本应当抄送同级人民检察院。 -/
@[legal_model] def recommendationCopyDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p1, methods := [.literal]
     conclusion := "提出安置教育建议的，应当将建议书副本抄送同级人民检察院。"
     scopeNote := "只核抄送义务，不核抄送后的监督效果。"
     externalFacts := ["是否已提出安置教育建议、是否已将建议书副本抄送同级人民检察院。"] },
    fun recommended copied => recommended.and copied⟩

theorem recommendationCopyDuty_iff (r c : FactStatus) :
    recommendationCopyDuty.expected r c = .established ↔
      r = .established ∧ c = .established := by
  cases r <;> cases c <;> decide

theorem recommendationCopyDuty_negated_iff (r c : FactStatus) :
    recommendationCopyDuty.expected r c = .negated ↔
      r = .negated ∨ c = .negated := by
  cases r <;> cases c <;> decide

/-! ## 二、第 30 条第 2 款：安置教育决定、决定书抄送与复议 -/

/-- 确有社会危险性的，罪犯服刑地的中级人民法院应当在罪犯刑满释放前作出安置教育决定。 -/
@[legal_model] def decisionDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p2, methods := [.literal]
     conclusion := "对于确有社会危险性的，罪犯服刑地的中级人民法院应当在罪犯刑满释放前作出责令其在刑满释放后接受安置教育的决定。"
     scopeNote := "只核决定义务的三个要件，不核决定内容是否合法。"
     externalFacts := ["是否确有社会危险性、作出决定的法院是否为罪犯服刑地的中级人民法院、决定是否在刑满释放前作出。"] },
    fun dangerous court beforeRelease =>
      if dangerous = .negated then .negated
      else (dangerous.and court).and beforeRelease⟩

theorem decisionDuty_iff (d c b : FactStatus) :
    decisionDuty.expected d c b = .established ↔
      d = .established ∧ c = .established ∧ b = .established := by
  cases d <;> cases c <;> cases b <;> decide

theorem decisionDuty_negated_iff (d c b : FactStatus) :
    decisionDuty.expected d c b = .negated ↔
      d = .negated ∨ c = .negated ∨ b = .negated := by
  cases d <;> cases c <;> cases b <;> decide

/-- 决定书副本应当抄送同级人民检察院。 -/
@[legal_model] def decisionCopyDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p2, methods := [.literal]
     conclusion := "作出安置教育决定的，决定书副本应当抄送同级人民检察院。"
     scopeNote := "只核抄送义务。"
     externalFacts := ["是否已作出安置教育决定、是否已将决定书副本抄送同级人民检察院。"] },
    fun decided copied => decided.and copied⟩

theorem decisionCopyDuty_iff (d c : FactStatus) :
    decisionCopyDuty.expected d c = .established ↔
      d = .established ∧ c = .established := by
  cases d <;> cases c <;> decide

theorem decisionCopyDuty_negated_iff (d c : FactStatus) :
    decisionCopyDuty.expected d c = .negated ↔
      d = .negated ∨ c = .negated := by
  cases d <;> cases c <;> decide

/-- 被决定安置教育的人员对决定不服的，可以向上一级人民法院申请复议。 -/
@[legal_model] def reconsiderationRight :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p2, methods := [.literal]
     conclusion := "被决定安置教育的人员对决定不服的，可以向上一级人民法院申请复议。"
     scopeNote := "只核申请复议的资格与受理法院层级。本条未规定申请期限、审查期限及复议是否停止执行，这些均留待外部认定，不在模型内补设。"
     externalFacts := ["是否为被决定安置教育的人员、是否对决定不服、是否向上一级人民法院申请。"] },
    fun subject dissatisfied superiorCourt =>
      (subject.and dissatisfied).and superiorCourt⟩

theorem reconsiderationRight_iff (s d c : FactStatus) :
    reconsiderationRight.expected s d c = .established ↔
      s = .established ∧ d = .established ∧ c = .established := by
  cases s <;> cases d <;> cases c <;> decide

theorem reconsiderationRight_negated_iff (s d c : FactStatus) :
    reconsiderationRight.expected s d c = .negated ↔
      s = .negated ∨ d = .negated ∨ c = .negated := by
  cases s <;> cases d <;> cases c <;> decide

/-! ## 三、第 30 条第 3 款：组织实施、年度评估与解除 -/

/-- 安置教育由省级人民政府组织实施。 -/
@[legal_model] def provincialOrganization : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art30p3, methods := [.literal]
     conclusion := "安置教育由省级人民政府组织实施。"
     scopeNote := "只核组织实施主体，不核具体执行机构。"
     externalFacts := ["组织实施主体是否为省级人民政府。"] },
    fun provincial => provincial⟩

theorem provincialOrganization_iff (p : FactStatus) :
    provincialOrganization.expected p = .established ↔ p = .established := by
  cases p <;> decide

theorem provincialOrganization_negated_iff (p : FactStatus) :
    provincialOrganization.expected p = .negated ↔ p = .negated := by
  cases p <;> decide

/-- 安置教育机构应当每年对被安置教育人员进行评估。 -/
@[legal_model] def annualEvaluationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p3, methods := [.literal]
     conclusion := "安置教育机构应当每年对被安置教育人员进行评估。"
     scopeNote := "按整年序核；年度起算、跨年折算与实际日历另核。评估义务与评估结论分开核。"
     externalFacts := ["是否属于被安置教育人员、实施评估的是否为安置教育机构、该年度是否已进行评估。"] },
    fun inPlacement institution evaluated =>
      (inPlacement.and institution).and evaluated⟩

theorem annualEvaluationDuty_iff (p i e : FactStatus) :
    annualEvaluationDuty.expected p i e = .established ↔
      p = .established ∧ i = .established ∧ e = .established := by
  cases p <;> cases i <;> cases e <;> decide

theorem annualEvaluationDuty_negated_iff (p i e : FactStatus) :
    annualEvaluationDuty.expected p i e = .negated ↔
      p = .negated ∨ i = .negated ∨ e = .negated := by
  cases p <;> cases i <;> cases e <;> decide

/-- 对于确有悔改表现、不致再危害社会的，安置教育机构应当及时提出解除安置教育的意见。 -/
@[legal_model] def releaseOpinionDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p3, methods := [.literal]
     conclusion := "对于确有悔改表现，不致再危害社会的，安置教育机构应当及时提出解除安置教育的意见。"
     scopeNote := "两个实质条件并列核，不以其中一项推定另一项。本条未规定评估后提出意见的具体期限，'及时'不折算为确定天数。"
     externalFacts := ["是否确有悔改表现、是否不致再危害社会、提出意见的主体是否为安置教育机构。"] },
    fun inPlacement reformed safe =>
      if inPlacement = .established then reformed.and safe else .undetermined⟩

theorem releaseOpinionDuty_iff (p r s : FactStatus) :
    releaseOpinionDuty.expected p r s = .established ↔
      p = .established ∧ r = .established ∧ s = .established := by
  cases p <;> cases r <;> cases s <;> decide

theorem releaseOpinionDuty_negated_iff (p r s : FactStatus) :
    releaseOpinionDuty.expected p r s = .negated ↔
      p = .established ∧ (r = .negated ∨ s = .negated) := by
  cases p <;> cases r <;> cases s <;> decide

/-- 解除安置教育的意见报决定安置教育的中级人民法院作出决定。 -/
@[legal_model] def releaseDecisionAuthority :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p3, methods := [.literal]
     conclusion := "解除安置教育的意见报决定安置教育的中级人民法院作出决定。"
     scopeNote := "只核作出解除决定的主体，不核该法院是否同意解除。"
     externalFacts := ["是否已提出解除安置教育的意见、作出决定的法院是否即为决定安置教育的中级人民法院。"] },
    fun opinion court => opinion.and court⟩

theorem releaseDecisionAuthority_iff (o c : FactStatus) :
    releaseDecisionAuthority.expected o c = .established ↔
      o = .established ∧ c = .established := by
  cases o <;> cases c <;> decide

theorem releaseDecisionAuthority_negated_iff (o c : FactStatus) :
    releaseDecisionAuthority.expected o c = .negated ↔
      o = .negated ∨ c = .negated := by
  cases o <;> cases c <;> decide

/-- 被安置教育人员有权申请解除安置教育。 -/
@[legal_model] def applicationRight :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p3, methods := [.literal]
     conclusion := "被安置教育人员有权申请解除安置教育。"
     scopeNote := "只核申请权。本条未规定受理期限、审查期限与准许条件，申请权不等同于解除结果。"
     externalFacts := ["是否属于被安置教育人员、是否已提出解除申请。"] },
    fun inPlacement applied => inPlacement.and applied⟩

theorem applicationRight_iff (p a : FactStatus) :
    applicationRight.expected p a = .established ↔
      p = .established ∧ a = .established := by
  cases p <;> cases a <;> decide

theorem applicationRight_negated_iff (p a : FactStatus) :
    applicationRight.expected p a = .negated ↔
      p = .negated ∨ a = .negated := by
  cases p <;> cases a <;> decide

/-! ## 四、第 30 条第 4 款：检察监督 -/

/-- 人民检察院对安置教育的决定和执行实行监督。 -/
@[legal_model] def procuratorateSupervision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30p4, methods := [.literal]
     conclusion := "人民检察院对安置教育的决定和执行实行监督。"
     scopeNote := "只核监督范围，不核监督方式与监督效果。"
     externalFacts := ["是否由人民检察院实施监督、监督对象是否包括安置教育的决定、监督对象是否包括安置教育的执行。"] },
    fun procuratorate overDecision overExecution =>
      (procuratorate.and overDecision).and overExecution⟩

theorem procuratorateSupervision_iff (p d e : FactStatus) :
    procuratorateSupervision.expected p d e = .established ↔
      p = .established ∧ d = .established ∧ e = .established := by
  cases p <;> cases d <;> cases e <;> decide

theorem procuratorateSupervision_negated_iff (p d e : FactStatus) :
    procuratorateSupervision.expected p d e = .negated ↔
      p = .negated ∨ d = .negated ∨ e = .negated := by
  cases p <;> cases d <;> cases e <;> decide

/-! ## 五、年度序列：第 30 条第 3 款解除触发条件的逐年核对 -/

/-- 一个年度评估结论的两个并列实质条件。 -/
@[legal_auxiliary "年度评估结论的记录类型，本身不承载第 30 条的法律判断；法律判断由 releaseOpinionDuty 与 annualEvaluationDuty 承载。"]
structure YearReview where
  reformed : FactStatus
  notDangerous : FactStatus

/-- 年度评估结论中只要「确有悔改表现」一项被否定，该年度的解除意见义务即不成立。
这是三值逻辑的否定占优，不是对评估结论的实体评价。 -/
theorem no_release_when_not_reformed (y : YearReview) (h : y.reformed = .negated) :
    releaseOpinionDuty.expected .established y.reformed y.notDangerous = .negated := by
  rw [h]; rfl

/-- 逐年列表中，只要每一年的「确有悔改表现」均被否定，解除意见义务在任何一年都不成立。 -/
theorem no_release_in_any_year (years : List YearReview)
    (h : years.all (fun y => y.reformed = .negated) = true) :
    years.all (fun y =>
      releaseOpinionDuty.expected .established y.reformed y.notDangerous = .negated) = true := by
  induction years with
  | nil => rfl
  | cons y rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨(decide_eq_true_eq).mpr (no_release_when_not_reformed y (of_decide_eq_true h.1)), ih h.2⟩

/-- 只要每年评估结论中「确有悔改表现」或「不致再危害社会」任一项被否定，
第 30 条第 3 款在任意多个年度内都不触发解除意见义务。
本定理只陈述第 30 条明示条件在给定年度序列下的触发结果，不认定该条是否完备，
也不推出被安置教育人可以无限期被安置教育——其他条件组合、
被安置教育人员的申请权（第 3 款末句）与检察监督（第 4 款）均未被本定理排除。 -/
theorem no_release_across_any_number_of_years :
    ∀ (n : Nat) (r s : FactStatus),
      r = .negated ∨ s = .negated →
      (List.replicate n (YearReview.mk r s)).all (fun y =>
        releaseOpinionDuty.expected .established y.reformed y.notDangerous = .negated) = true := by
  intro n r s h
  have single : releaseOpinionDuty.expected .established r s = .negated := by
    rcases h with h | h
    · exact no_release_when_not_reformed (YearReview.mk r s) h
    · subst h; cases r <;> decide
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.all_cons, Bool.and_eq_true]
    exact ⟨(decide_eq_true_eq).mpr single, ih⟩

/-- 相应地，年度评估义务在同一序列下逐年成立：每年都评估本身并不解除安置教育。 -/
theorem annual_duty_holds_every_year (years : List YearReview) :
    years.all (fun _ => annualEvaluationDuty.expected .established .established .established
      = .established) = true := by
  induction years with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨by decide, ih⟩

/-! ## 六、防止跨款错引与漏引 -/

example :
    [assessmentDuty.reading.source, hearingDuty.reading.source,
     recommendationDuty.reading.source, recommendationCopyDuty.reading.source,
     decisionDuty.reading.source, decisionCopyDuty.reading.source,
     reconsiderationRight.reading.source, provincialOrganization.reading.source,
     annualEvaluationDuty.reading.source, releaseOpinionDuty.reading.source,
     releaseDecisionAuthority.reading.source, applicationRight.reading.source,
     procuratorateSupervision.reading.source].map
      (fun x => (x.provision.article, x.provision.paragraph)) =
      [(30, "1"), (30, "1"), (30, "1"), (30, "1"), (30, "2"), (30, "2"),
       (30, "2"), (30, "3"), (30, "3"), (30, "3"), (30, "3"), (30, "3"),
       (30, "4")] := by
  decide

example :
    (assessmentDuty.reading.source.provision.law,
     assessmentDuty.reading.source.provision.edition) =
      (LawSource.LawIdentity.registered "cn_04_060", "2018-04-27") := by
  decide

end CnLaw.Semantics.Counterterrorism.PlacementEducation
