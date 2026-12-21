window.laiuExpressionEdges = [
  {
    "id": 12, "question": "Какое из двух чувств сильнее?",
    "answers": ["Надежда","Страх"],
    "variants": [
      {"form":"earlyHope","key":0,"text":"и лэ мэу ааму на нэм ооу тэ а роки лу эт"},
      {"form":"earlyFear","key":1,"text":"и лэ мэу ооу на нэм ааму тэ а роки лу эт"},
      {"form":"adverbHope","key":0,"text":"и лэлэ мэу ааму на нэм ооу тэ а роки лу эт"},
      {"form":"adverbFear","key":1,"text":"и лэлэ мэу ооу на нэм ааму тэ а роки лу эт"},
      {"form":"expandedHope","key":0,"text":"лэлэ и мэу лэ ааму тэ а роки лу эт на и нэм лэ ооу тэ а роки лу эт"},
      {"form":"expandedFear","key":1,"text":"лэлэ и мэу лэ ооу тэ а роки лу эт на и нэм лэ ааму тэ а роки лу эт"}
    ]
  },
  {
    "id": 13, "question": "Ждут ли от слушателя ответа?",
    "answers": ["Нет, человек сообщает о своём незнании","Да, человек задаёт вопрос о себе"],
    "variants": [
      {"form":"short","key":0,"text":"и ли та тэ у роки лу эм"},
      {"form":"direct","key":1,"text":"и ли та тэ у роки лу эт эм"},
      {"form":"closed","key":0,"text":"и ли та тэ у роки лу эм эт"}
    ]
  },
  {
    "id": 14, "question": "Что ограничено словом «только»?",
    "answers": ["Кому дадут воду","Какие сведения она сообщает"],
    "variants": [
      {"form":"recipient","key":0,"text":"о мит тэ а му лу ил куа и бу эт"},
      {"form":"message","key":1,"text":"о мит тэ а му лу ил куа и эт бу"}
    ]
  },
  {
    "id": 15, "question": "О каком действии спрашивают?",
    "answers": ["Слышать землю","Слушать собеседника","Слушать землю"],
    "variants": [
      {"form":"hear","key":0,"text":"и би са эм"},
      {"form":"you","key":1,"text":"и бис а эм"},
      {"form":"earth","key":2,"text":"и бис са эм"},
      {"form":"hearNow","key":0,"text":"и би лэ са эм"},
      {"form":"youNow","key":1,"text":"и бис лэ а эм"},
      {"form":"earthNow","key":2,"text":"и бис лэ са эм"}
    ]
  },
  {
    "id": 16, "question": "Кого, по словам говорящего, он понимает?",
    "answers": ["Собеседника","Третье лицо"],
    "variants": [
      {"form":"bare","key":"unsaid","text":"и тим эм"},
      {"form":"explicit","key":1,"text":"и тим э эм"},
      {"form":"marked","key":1,"text":"и тим ас э эм"},
      {"form":"pause","key":"unsaid","text":"и тим · эм"},
      {"form":"objectPause","key":1,"text":"и тим э · эм"},
      {"form":"listener","key":0,"text":"и тим а эм"}
    ]
  },
  {
    "id": 17, "question": "Кого боится говорящий?",
    "answers": ["Собеседника","Себя"],
    "variants": [
      {"form":"object","key":0,"text":"и нэм лэ а ааму"},
      {"form":"mood","key":"unsaid","text":"и нэм лэ ааму"},
      {"form":"marked","key":0,"text":"и нэм лэ ас а ааму"}
    ]
  },
  {
    "id": 18, "question": "Что человек говорит о зрении?",
    "answers": ["Может видеть собеседника","Не видит собеседника"],
    "variants": [
      {"form":"able","key":0,"text":"и лип пи а"},
      {"form":"negative","key":1,"text":"и ли пи а"},
      {"form":"ableNow","key":0,"text":"и лип лэ пи а"},
      {"form":"negativeNow","key":1,"text":"и ли пи лэ а"},
      {"form":"pauseAble","key":0,"text":"и лип · пи а"},
      {"form":"pauseNegative","key":1,"text":"и ли · пи а"}
    ]
  },
  {
    "id": 19, "question": "Как связаны во времени надежда и страх?",
    "answers": ["У них есть общий момент","Страх следует за надеждой"],
    "variants": [
      {"form":"together","key":0,"text":"лэлэ и мэу лэ на и нэм лэ"},
      {"form":"after","key":1,"text":"оту тэ и мэу лэ эт · и нэм лэ"}
    ]
  },
  {
    "id": 20, "question": "Из какой точки времени она представляла этот момент?",
    "answers": ["Из нынешней","Из будущей"],
    "variants": [
      {"form":"present","key":0,"text":"о мит ло тэ о ро ло тэ о мэти ло эн лэ тэ о мэло ло тэ то лури ри ло ри эт эт эт эт"},
      {"form":"future","key":1,"text":"о мит ло тэ о ро ло тэ о мэти ло эн лу тэ о мэло ло тэ то лури ри ло ри эт эт эт эт"}
    ]
  }
];
