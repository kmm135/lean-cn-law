## 反恐怖主义法 · 安置教育的评估、解除与监督

[《中华人民共和国反恐怖主义法》](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201912/t20191211_1055941.html)（`cn_04_060`）2015 年 12 月 27 日通过，2016 年 1 月 1 日起施行。本专题只用[2018 年 4 月 27 日修正、当日施行的版本](https://renda.bjtzh.gov.cn/renda/zlk/flfg/2026052215393447568/index.shtml)，第 30 条四款正文与北京市人民政府法规库刊载文本、正义网刊载文本逐字一致，含标点。

模块 `CnLaw.Semantics.Administrative.Counterterrorism.PlacementEducation`，定理前缀 `CnLaw.Semantics.Counterterrorism.PlacementEducation`。每次查询同一被安置教育人员、同一安置教育决定和同一年度评估。年度为连续整年序，不折算实际日历。

| 条款 | 改变哪个事实会改变判断 | 定理 |
| --- | --- | --- |
| 第30条第1款 | 对被判处徒刑以上刑罚的恐怖活动罪犯和极端主义罪犯，监狱、看守所应当在刑满释放前进行社会危险性评估。评估应当听取有关基层组织和原办案机关的意见。任一前置身份或来源意见被否定，评估义务即被否定。 | `assessmentDuty_iff`、`assessmentDuty_negated_iff`、`hearingDuty_iff`、`hearingDuty_negated_iff` |
| 第30条第1款 | 经评估具有社会危险性的，监狱、看守所应当向罪犯服刑地的中级人民法院提出安置教育建议，并将建议书副本抄送同级人民检察院。评估未认定具有社会危险性的，建议义务不成立；建议书抄送义务随建议义务同判。 | `recommendationDuty_iff`、`recommendationDuty_negated_iff`、`recommendationCopyDuty_iff`、`recommendationCopyDuty_negated_iff` |
| 第30条第2款 | 对于确有社会危险性的，罪犯服刑地的中级人民法院应当在罪犯刑满释放前作出安置教育决定，决定书副本抄送同级人民检察院。被决定安置教育的人员对决定不服的，可以向上一级人民法院申请复议。决定义务、抄送义务或复议申请权的任一要件被否定，对应判断即被否定。 | `decisionDuty_iff`、`decisionDuty_negated_iff`、`decisionCopyDuty_iff`、`decisionCopyDuty_negated_iff`、`reconsiderationRight_iff`、`reconsiderationRight_negated_iff` |
| 第30条第3款 | 安置教育由省级人民政府组织实施。安置教育机构应当每年对被安置教育人员进行评估。主体身份或年度评估要件被否定时对应判断被否定。 | `provincialOrganization_iff`、`provincialOrganization_negated_iff`、`annualEvaluationDuty_iff`、`annualEvaluationDuty_negated_iff` |
| 第30条第3款 | 对于确有悔改表现、不致再危害社会的，安置教育机构应当及时提出解除安置教育的意见，报决定安置教育的中级人民法院作出决定。两个实质条件并列核，不以其中一项推定另一项；只有主体确定为安置教育机构且任一实质条件被否定时，意见义务才被否定，主体未决时保留未决。 | `releaseOpinionDuty_iff`、`releaseOpinionDuty_negated_iff`、`releaseDecisionAuthority_iff`、`releaseDecisionAuthority_negated_iff` |
| 第30条第3款末句 | 被安置教育人员有权申请解除安置教育。申请权不等同于解除结果；主体或申请行为被否定时权利判断被否定。 | `applicationRight_iff`、`applicationRight_negated_iff` |
| 第30条第4款 | 人民检察院对安置教育的决定和执行实行监督。监督对象任一要件被否定时监督判断被否定。 | `procuratorateSupervision_iff`、`procuratorateSupervision_negated_iff` |
| 第30条第3款·年度序列 | 只要每年的评估结论中「确有悔改表现」或「不致再危害社会」任一项被否定，解除意见义务在任意多个年度内均不触发。同时，每年都评估这一义务本身逐年成立。 | `no_release_when_not_reformed`、`no_release_in_any_year`、`no_release_across_any_number_of_years`、`annual_duty_holds_every_year` |

上述每条 `_iff` 建立侧定理均配有对应的 `_negated_iff` 否定侧定理（共 13 对）：对多要件并列的模型，任一要件被否定即否定该法律判断；对解除意见义务，仅在主体确定为安置教育机构且任一实质条件被否定时判断才被否定，主体身份未决时保留未决。正反两侧合起来对每个模型构成 `FactStatus` 三值完备刻画。

### 本专题未覆盖与待外部认定的范围

- **期限**。第 30 条未规定社会危险性评估后的建议期限、安置教育决定的作出期限、年度评估后提出解除意见的期限、申请复议的期限与审查期限，也未规定安置教育的最长期限或累计上限。本模块不补设任何期限，'及时'不折算为确定天数。相关期限是否由其他规范或配套安排补足，须外部认定。
- **执行效力**。第 30 条未规定复议是否停止执行、解除申请被驳回后的救济路径，本模块不推定。
- **年度起算**。年度评估义务的起算日、跨年折算与实际日历由外部核定，模型只按整年序核。
- **主体资格**。被安置教育人身份、评估结论、法院决定与检察监督各自独立核定，模型不相互推定。

### 与语义对照台账的关系

本专题对应 300 部法律语义对照排查台账中编号 `5468195e0c91` 与 `cbbb4de9c2bf` 两条候选，此前两条均标为 `doctrinal_review_only`（仅法学待复核、无 Lean 模型）。本模块按第 30 条明示条件建立可核验的模型与定理，**不改变其定性**：该条是否完备、属于立法技术瑕疵、待补解释空白还是立法有意留白，仍待法学复核。`no_release_across_any_number_of_years` 只陈述第 30 条第 3 款明示条件在给定年度序列下的触发结果，不推出被安置教育人可以无限期被安置教育——「不致再危害社会」条件、被安置教育人员的申请权（第 3 款末句）与检察监督（第 4 款）均未被该定理排除。

**可核对的文本事实**。按上述 2018 年修正文本全文检索，「安置教育」共出现 11 处，全部位于第 30 条；第 31 条及以后条文不含该制度任何期限规定。这一事实本身可由任何人按公开文本复核，但不构成对该条完备性的法律判断。
